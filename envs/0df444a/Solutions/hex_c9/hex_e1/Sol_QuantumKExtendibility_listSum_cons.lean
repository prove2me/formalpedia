-- Prove2me | solution 1 for QuantumKExtendibility.listSum_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:28:00.096997+00:00
-- url     : https://prove2.me/submissions/0bec1162-b5d6-4c78-815d-a2b3afb3fd00

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (a : Int) (xs : List Int) :
    listSum (a :: xs) = a + listSum xs := by
  have hgen : ∀ (l : List Int) (init : Int),
      l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init
      simp only [List.foldl]
      rw [ih (init + x), ih (0 + x)]
      omega
  unfold listSum
  simp only [List.foldl]
  rw [hgen xs (0 + a)]
  omega
