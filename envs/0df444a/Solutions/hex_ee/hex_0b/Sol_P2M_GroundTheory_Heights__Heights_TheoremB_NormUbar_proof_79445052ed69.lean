-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_NormUbar_proof_79445052ed69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:56.626187+00:00
-- url     : https://prove2.me/submissions/425e5544-bd0f-48d4-8e12-7aa859090ed2

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_d8.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PNormUbar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace NormUbar
theorem _root_.solution : NormUbar.Statement := by
  intro d u τ
  have hN : (d.N : ℝ) ≠ 0 := by
    have := d.two_le_N
    exact_mod_cast (by omega : d.N ≠ 0)
  have hNpos : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
  have key : (d.N : ℝ) * |ubar d u τ| = |∑ i : Fin d.N, u (τ, i)| := by
    unfold ubar
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d.N : ℝ)), ← mul_assoc,
      mul_one_div_cancel hN, one_mul]
  rw [key]
  exact abs_sum_le_sum_abs _ _
end NormUbar
end GroundTheory.Heights₂.Heights.TheoremB
