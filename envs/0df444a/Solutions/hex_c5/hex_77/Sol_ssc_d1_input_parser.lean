-- Prove2me | solution 1 for ssc_d1_input_parser
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:38.44946+00:00
-- url     : https://prove2.me/submissions/0efe42d9-b458-4d5a-ac47-6b962d875400

import Definitions.hex_da.hex_f8.Def_SscNetworkReader
open Ssc Ssc.D1 Ssc.PortReadFacts

private theorem rowRead {e : ℕ} (p : List (Fin e)) (d : List Bool) (tail : List Symbol) :
    Reader.row e (encodeTensorVertex p d++tail)=some (⟨p,d⟩,tail) := by
  have many (t : List Symbol) := manyRead (Reader.index e) (fun i : Fin e=>unary i.val) id (fun i=>indexRead i) p t
  simp [Reader.row,encodeTensorVertex,List.append_assoc,unaryRead,many,readBits]

private theorem tableRead {e n : ℕ} (p : Fin n→List (Fin e)) (d : Fin n→List Bool) (tail : List Symbol) :
    Reader.many (Reader.row e) n ((List.finRange n).flatMap (fun i=>encodeTensorVertex (p i) (d i))++tail)=
      some ((List.finRange n).map (fun i => (⟨p i,d i⟩ : Reader.Row e)),tail) := by
  simpa using manyRead (Reader.row e) (fun i=>encodeTensorVertex (p i) (d i))
    (fun i=> (⟨p i,d i⟩ : Reader.Row e)) (fun i=>rowRead (p i) (d i)) (List.finRange n) tail

private theorem lookup {e n : ℕ} (f : Fin n→Reader.Row e) (i : Fin n) :
    Reader.rowAt ((List.finRange n).map f) i=f i := by
  simp [Reader.rowAt,i.isLt]

theorem solution (I : Ssc.D1.Input) (tail : List Ssc.Symbol) :
    Ssc.D1.Reader.network (Ssc.D1.encode I++tail)=some (I,tail) := by
  cases I with
  | mk s p k l r e lp rp ld rd =>
    simp [Reader.network,encode,encodePortNetwork,List.append_assoc,unaryRead,tableRead,lookup]
