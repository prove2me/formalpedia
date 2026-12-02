-- Prove2me | solution 1 for DeGiorgi.one_le_localWeakHarnackBase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:02.698933+00:00
-- url     : https://prove2.me/submissions/fde9558b-e9f3-4a8d-aab8-72532941a730

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Theorems.hex_77.hex_72.Thm_DeGiorgi_one_le_C_weakHarnack_of
import Theorems.hex_11.hex_86.Thm_DeGiorgi_weak_harnack_decay_exp_nonneg


set_option autoImplicit false
noncomputable section
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] (hd : 2 < (d : ℝ)) :
    1 ≤ localWeakHarnackBase d := by
  unfold localWeakHarnackBase
  have hcm : 1 ≤ C_weakHarnack_of d := by
    exact one_le_C_weakHarnack_of (d := d)
  have hpow : 1 ≤ (d : ℝ) ^ (weak_harnack_decay_exp d) := by
    have hd_one : 1 ≤ (d : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
    have hdecay_nonneg : 0 ≤ weak_harnack_decay_exp d :=
      weak_harnack_decay_exp_nonneg (d := d) hd
    exact Real.one_le_rpow hd_one hdecay_nonneg
  exact one_le_mul_of_one_le_of_one_le hcm hpow
end DeGiorgi
