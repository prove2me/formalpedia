-- Prove2me | solution 1 for SqrtCDS.matrixWalsh
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:47:13.887953+00:00
-- url     : https://prove2.me/submissions/6f9641ea-a574-4674-acb2-ac923aca61b2

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Theorems.hex_f4.hex_1e.Thm_QuantumCDS_mean_operator_rigidity



open SqrtCDS
open QuantumCDS

theorem solution : QuantumCDS.MatrixWalshBound := by
  obtain ⟨c, δ, hc, hδ, H⟩ := mean_operator_rigidity
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 / c) ^ 2)
  refine ⟨c / 2, δ, by positivity, hδ, k, ?_⟩
  intro n hn r A B _ _ _ _ _ _ M hr hm
  have h := H n r A B M hr hm
  have hs : 2 / c ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (hk.trans (Nat.cast_le.mpr hn))
  have htwo : 2 ≤ Real.sqrt n * c := (div_le_iff₀ hc).mp hs
  have hr' : 1 ≤ (r : ℝ) := by
    cases r with
    | zero => norm_num at h; linarith
    | succ r => exact_mod_cast Nat.succ_pos r
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < 1 + (r : ℝ)) (by linarith : 1 + (r : ℝ) ≤ 2 * r)
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at hu
  linarith
