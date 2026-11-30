-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cauchy.rate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:47:08.422484+00:00
-- url     : https://prove2.me/submissions/f9529b5a-157f-4f6e-a23f-d7cba3662b48

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy
namespace GlobalTheory.Mean4O.Cauchy
theorem _root_.solution (e : ℕ) {K C R : ℝ} (hK : 0 ≤ K) (hR : Real.exp 2 ≤ R) :
    2 * K / R * C + 2 * K * (C * Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R) ≤
      4 * K * |C| * (Real.log R ^ (e + 1) / Real.sqrt R) := by
  have h1 : (1 : ℝ) ≤ R := le_trans (Real.one_le_exp (by norm_num)) hR
  have h0 : 0 < R := by linarith
  have hl : 2 ≤ Real.log R := by rw [Real.le_log_iff_exp_le h0]; exact hR
  have hs0 : 0 < Real.sqrt R := Real.sqrt_pos.2 h0
  have hs1 : Real.sqrt R ≤ R := by
    rw [Real.sqrt_le_left h0.le]; nlinarith
  have hp : 1 ≤ Real.log R ^ (e + 1) := one_le_pow₀ (by linarith)
  have a1 : 1 / R ≤ Real.log R ^ (e + 1) / Real.sqrt R := div_le_div₀ (by linarith) hp hs0 hs1
  have a2 : Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R ≤ Real.log R ^ (e + 1) / Real.sqrt R := by
    rw [Real.log_sqrt h0.le]
    gcongr
    linarith
  have a3 : 0 ≤ Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R := by
    rw [Real.log_sqrt h0.le]; positivity
  have b1 : C * (1 / R) ≤ |C| * (Real.log R ^ (e + 1) / Real.sqrt R) :=
    mul_le_mul (le_abs_self C) a1 (by positivity) (abs_nonneg C)
  have b2 : C * (Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R) ≤ |C| * (Real.log R ^ (e + 1) / Real.sqrt R) :=
    mul_le_mul (le_abs_self C) a2 a3 (abs_nonneg C)
  have c1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show 0 ≤ 2 * K by linarith)
  calc _ = 2 * K * (C * (1 / R) + C * (Real.log (Real.sqrt R) ^ (e + 1) / Real.sqrt R)) := by ring
    _ ≤ _ := c1
    _ = _ := by ring
end GlobalTheory.Mean4O.Cauchy
