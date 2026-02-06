Inductive Nat:=
  | Z :Nat
  | S :Nat ->Nat.

Fixpoint add (m n:Nat):Nat :=
  match m with
  | Z => n
  | S a => S (add a n)
  end.

Theorem add_z: forall (n :Nat) , add n Z = n.
Proof.
intros. induction n.
simpl. reflexivity.
simpl. rewrite IHn. reflexivity.
Qed.

Theorem add_s : forall (n m:Nat) , add n (S m) =S (add n m).
Proof.
intros. induction n.
simpl. reflexivity.
simpl. rewrite IHn. reflexivity.
Qed.

Theorem add_com: forall (n m:Nat) , add m n= add n m.
Proof.
intros. induction n.
simpl. rewrite add_z. reflexivity.
simpl. rewrite add_s. rewrite IHn. reflexivity.
Qed.

Theorem add_ass: forall (n m o:Nat), add n (add m o) = add (add n m) o.
Proof.
intros. induction n.
simpl. reflexivity.
simpl. rewrite IHn. reflexivity.
Qed.

Inductive Natlist :=
  |Nil:Natlist
  |Cons:Nat->Natlist->Natlist.

Fixpoint cat ( l1 l2:Natlist):Natlist :=
  match l1 with
  | Nil => l2
  | Cons x xs => Cons x (cat xs l2)
  end.


(** impossible pas comutatif **)




Fixpoint add1 (l :Natlist):Natlist :=
  match l with
  | Nil => Nil
  | Cons x xs => Cons (S  x) (add1 xs)
  end.

Fixpoint map (f :Nat->Nat) (l :Natlist):Natlist :=
  match l with
  | Nil  => Nil
  | Cons x xs => Cons (f  x) (map f xs)
  end.

Inductive Tree :=
  | Leaf:Tree
  | Node :Nat ->Tree ->Tree->Tree.


Fixpoint size (t :Tree):Nat :=
  match t with 
  | Leaf => Z
  | Node n t1 t2 =>  S (add (size t1)  (size t2))
  end.



Fixpoint tmap (f:Nat ->Nat) (t:Tree):Tree :=
  match t with 
  | Leaf => Leaf 
  | Node n t1 t2 => Node (f n) (tmap f t1)  (tmap f t2)
  end.

Theorem taille: forall (t:Tree) (f:Nat ->Nat), size (tmap f t) = size t .
Proof.
intros. induction t.
simpl. reflexivity.
simpl. rewrite IHt1. rewrite IHt2. reflexivity.
Qed.







