-- Prove2me | solution 1 for StabilizerChromaticChasm.listProd_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:47:58.278986+00:00
-- url     : https://prove2.me/submissions/d7ba6085-8e61-4a24-9244-6cf94c9ba30b

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution {α β : Type} (A : List α) (B : List β) :
    (listProd A B).length = A.length * B.length := by
  induction A with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have h := ih
    simp only [listProd] at h
    rw [h]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
