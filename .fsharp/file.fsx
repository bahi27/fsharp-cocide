type Tree =
    |Val of int
    |Node of Tree*Tree


let exp=Node(Val 17,Node(Val 8, Val 15)) 

let rec tmap f exp=
    match exp with
    |Val a ->Val (f a)
    |Node (m , n) -> Node (tmap f m , tmap f n)
printfn "%A" (tmap (fun x -> x+1) exp)

let rec size exp=
    match exp with
    | Val a -> 1
    | Node (m , n) ->  (size m) + (size n)
printfn "%A" (size exp)