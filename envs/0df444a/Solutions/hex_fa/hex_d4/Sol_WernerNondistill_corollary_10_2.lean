-- Prove2me | solution 1 for WernerNondistill.corollary_10_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:14:08.022495+00:00
-- url     : https://prove2.me/submissions/4a602797-c903-4ebe-9c75-e1f85764be25

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Theorems.hex_07.hex_fe.Thm_WernerNondistill_corollary_10_1

open Matrix

open WernerNondistill in
/-- **Corollary 10.2** (sharp `4 × 4` Kronecker-sum inequality): the case `m = n = 4` of
Corollary 10.1, where `1/4 + 1/4 = 1/2` gives `κ_{4,4} = 2`. -/
theorem solution :
    (∀ A B : Matrix (Fin 4) (Fin 4) ℂ, A.trace = 0 → B.trace = 0 →
      kyFan2Sq (kronSum A B) ≤ 2 * (frobSq A + frobSq B)) ∧
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A.trace = 0 ∧ B.trace = 0 ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      kyFan2Sq (kronSum A B) = 2 * (frobSq A + frobSq B) := by
  have h := WernerNondistill.corollary_10_1 4 4 (by norm_num) (by norm_num)
  have hk : kappa 4 4 = 2 := by
    unfold kappa
    rw [if_pos (by norm_num)]
  rw [hk] at h
  exact h
