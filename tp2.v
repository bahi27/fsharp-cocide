Inductive Nat :=
  |Z:Nat
  |S:Nat ->Nat.

Fixpoint add(n:Nat) (m:Nat) :Nat :=
  match n with
  |Z  => m
  |S n0 => S(add n0 m)
  end.

Fixpoint mull (n:Nat) (m:Nat):Nat :=
  match n with
  | Z     => Z
  | S n0  =>add m (mull n0 m)
  end.

Theorem mult_z : forall (m:Nat) , Z = mull m Z.
Proof.
intros. induction m.
simpl. reflexivity.
simpl. rewrite <- IHm. reflexivity.
Qed.
Theorem mult_s : forall (n m:Nat) ,add m (mult m n) = mult m (S n).

Theorem mull_com : forall (n m : Nat) , mull n m = mull m n.
Proof.
intros. induction n.
simpl. rewrite  <- mult_z. reflexivity.
simpl. rewrite IHn.
Qed.
Theorem add_Z: forall (n:Nat) , add n Z = n.
Proof.
intro n. induction n.
simpl. reflexivity.
simpl. rewrite IHn. reflexivity.
Qed.

Theorem add_S: forall (n:Nat) (m:Nat), add n (S m) = S (add n m).
Proof.
intro n. intro m. induction n.
simpl. reflexivity.
simpl.  rewrite IHn. reflexivity.
Qed.

Theorem add_com : forall (n:Nat) (m:Nat)    ,add n m =add m n.
Proof.
intros. induction n.
simpl. rewrite add_Z. reflexivity.
simpl. rewrite IHn. rewrite add_S. reflexivity.
Qed.

Theorem add_ass: forall (n m o:Nat), add n (add m o) = add (add n m) o.
Proof.
intros. induction n.
simpl. reflexivity.
simpl. rewrite IHn. reflexivity.
Qed. 

Inductive Natlist :=
  |Nil : Natlist
  |cons: Nat -> Natlist ->Natlist.


Fixpoint cat (l1:Natlist) (l2:Natlist):Natlist :=
  match l1 with
  | Nil    => l2
  | cons n l0 => cons n (cat l0 l2)
  end.


Theorem cat_com: forall (l1 l2:Natlist) , cat l1 l2 = cat l2 l1.
Proof.
Abort. (**PAS VRAI !!**)

Theorem cat_ass: forall (l1 l2 l3:Natlist), cat l1 (cat l2 l3) = cat (cat l1 l2) l3.
Proof.
intros. induction l1.
simpl. reflexivity.
simpl. rewrite IHl1. reflexivity.
Qed.

Fixpoint len (l:Natlist):Nat :=
  match l with
  |Nil       => Z
  |cons n l0 => S (len l0)
  end.

Theorem len_cat : forall (l1 l2:Natlist), len (cat l1 l2) = add (len l1) (len l2).
Proof.
intros. induction l1. 
simpl. reflexivity.
simpl. rewrite IHl1. reflexivity.
Qed.

Fixpoint add1 (l :Natlist):Natlist :=
  match l with
  | Nil      => Nil
  |cons n l0 =>cons (S n) ( add1 l0)
  end.


Theorem len_add1: forall (l :Natlist) , len (add1 l) =len l.
Proof.
intro l. induction l.
simpl. reflexivity.
simpl. rewrite IHl. reflexivity.
Qed.

Theorem add_cat : forall (l1 l2:Natlist) , add1 (cat l1 l2) = cat (add1 l1) (add1 l2).
Proof.
intros. induction l1.
simpl. reflexivity.
simpl. rewrite IHl1. reflexivity.
Qed.

Fixpoint map  (f:Nat->Nat) (l:Natlist):Natlist :=
  match l with
  | Nil      => Nil
  |cons n l0 =>cons (f n) ( map f l0)
  end.

Theorem  add_map: forall (l:Natlist) , add1 l = map S l.
Proof.
intros. induction l.
simpl. reflexivity.
simpl. rewrite IHl. reflexivity.
Qed.


Fixpoint sum (l:Natlist):Nat :=
  match l with
  | Nil => Z
  |cons n l0 =>add n (sum l0)
  end.

Theorem sum_at: forall (l1 l2:Natlist) , sum (cat l1 l2) = add (sum l1) (sum l2).
Proof.
intros. induction l1.
simpl. reflexivity.
simpl. rewrite IHl1. rewrite add_ass. reflexivity.
Qed.

(** QUESTION 20 À 23 PAS FAIT EN COURS **)





Fixpoint reduce (v:Nat) (f:Nat ->Nat ->Nat) (l:Natlist):Nat :=
  match l with
  | Nil => v
  |cons n l0 =>add n (reduce v f l0)
  end.


Theorem sum_red: forall (l:Natlist) , sum l = reduce Z add l.
Proof.
intros. induction l.
simpl. reflexivity.
simpl. rewrite IHl. reflexivity.
Qed.


Inductive Tree :=
  | Leaf :Tree
  | Node :Nat -> Tree ->Tree ->Tree.


Fixpoint size (t:Tree):Nat :=
  match t with
  |Leaf          => Z
  |Node  n t1 t2 => S (add (size  t1) (size t2))
  end.

Fixpoint tmap (f:Nat ->Nat) (t:Tree):Tree :=
  match t with
  |Leaf          => Leaf
  |Node  n t1 t2 => Node (f n) (tmap f t1) (tmap f t2)
  end.

Theorem taille: forall (t :Tree) (f:Nat ->Nat) , size ( tmap f t) = size t. 
Proof.
intros. induction t.
simpl. reflexivity.
simpl. rewrite IHt1. rewrite IHt2. reflexivity.
Qed.

(** faire la multiplaction et montrer qu'elle est reflexive **)



