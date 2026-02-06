let rec iter v f n =
   match n with
   | 0   ->  v
   | b   ->  f b  (iter v f (b-1))

printfn "%A"  (iter 1 (*) 4)

let power x n = iter 1 (fun n r ->x*r) n 
printfn "%A" (power 2 3)

let range i= iter [] (fun n r -> (10-n)::r) i 

printfn "%A" (range 8)

(** 
let powers x max = iter [] (fun n r -> power x (max -n)::r ) max
printfn "%A" (powers 1 10) 

**)
let max x y = if x > y then x else y 

let rec reduce v f l =
   match l with
   |[]    -> v
   |x::xs -> f x  (reduce v f xs)
printfn "%A" (reduce 1 (max) [1;2;0;9;8])

let cat l1 l2 = reduce l2 (fun n r -> n::r ) l1

printfn "%A" (cat [1;2] [2;3]) 

let Inc l = reduce [] (fun n r -> (n+1)::r ) l
printfn "%A" (Inc [1;2]) 
let map f l = reduce [] (fun n r -> f n::r ) l 

let rec map2 v f l1 l2 =
   match l1 ,l2 with
   | [] ,[]  -> v
   |x::xs, y::ys -> f x y::(map2 v f xs ys)
printfn "%A" (map2 [] (*) [1 ;0] [1 ; 2])
(**
let elem x l f = reduce [] (fun n r ->(fun x r ->if (f x) then x::r else r )) l
printfn "%A" (elem 0 [2;1;0;4] (=)) 
**)

type Exp = 
   |Val of int 
   |Add of Exp * Exp 
let e =Add(Val 1,Val 2)
let rec display e=
   match e with
   | Val b -> string b 
   | Add(a,b) -> (display a) + " + " + (display b)

printfn "%A" (display e)
