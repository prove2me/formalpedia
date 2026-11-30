-- Prove2me | solution 1 for AgnosticTNS.Aux.LCT.lc_tree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:13.215136+00:00
-- url     : https://prove2.me/submissions/97a0c2bd-8e2d-4cf4-96a8-557f214f2ee1

import Mathlib
import Theorems.hex_20.hex_04.Thm_AgnosticTNS_Aux_S5_corollary_5_6
import Theorems.hex_dc.hex_7e.Thm_AgnosticTNS_Aux_C515_tree_contraction_complexity

open AgnosticTNS AgnosticTNS.Supplement in
theorem solution {n : ℕ} (d χ : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ n) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    lcGraph d T χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ (T.maxDegree - 1)))) := by
  refine (AgnosticTNS.Aux.S5.corollary_5_6 n d χ T hT.connected hn hd hχ).trans ?_
  have hcc := (AgnosticTNS.Aux.C515.tree_contraction_complexity T hT hn).2
  apply min_le_min le_rfl
  apply Nat.mul_le_mul_left
  apply max_le_max le_rfl
  exact Nat.clog_mono_right _ (Nat.pow_le_pow_right hχ hcc)
