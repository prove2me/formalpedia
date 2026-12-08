-- Prove2me | solution 1 for DiscreteLogCore.moore_2x2_det_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:14:30.111577+00:00
-- url     : https://prove2.me/submissions/11b516e6-df38-4b18-841d-862f219322e2

import Definitions.hex_47.hex_08.Def_DiscreteLogCore_9V5R3K

open DiscreteLogCore

theorem solution (q : Nat) (a b : Int) :
    a * ipow b (q + 1) - b * ipow a (q + 1) = (a * b) * (ipow b q - ipow a q) := by
  have hb : ipow b (q + 1) = b * ipow b q := rfl
  have ha : ipow a (q + 1) = a * ipow a q := rfl
  rw [hb, ha, Int.mul_sub, ← Int.mul_assoc a b, ← Int.mul_assoc b a, Int.mul_comm b a]
