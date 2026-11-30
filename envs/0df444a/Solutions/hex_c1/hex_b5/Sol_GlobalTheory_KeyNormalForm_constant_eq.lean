-- Prove2me | solution 1 for GlobalTheory.KeyNormalForm.constant_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:03:24.623129+00:00
-- url     : https://prove2.me/submissions/a2132ade-eb95-4879-a72a-5577c14d61b0

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
open Complex Matrix
variable {g : ℕ}
namespace GlobalTheory.KeyNormalForm
theorem _root_.solution (g : ℕ) {m c d y : ℝ} (hm : 0 < m) (hc : 0 < c) (hd : 0 < d) (hy : 0 < y) :
    m ^ 4 / c ^ 8 * (c ^ 2 * (Real.sqrt (2 ^ g * y))⁻¹) ^ 4 *
      (d ^ 2 * y / (Real.pi ^ g * (((2 * Real.pi)⁻¹) ^ g * m * d) ^ 2)) ^ 2 = (2 * Real.pi) ^ (2 * g) := by
  have h1 : Real.sqrt (2 ^ g * y) ^ 4 = (2 ^ g * y) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have h2 := Real.pi_pos
  rw [mul_pow (c ^ 2), inv_pow, h1, inv_pow, mul_comm 2 g, pow_mul, mul_pow 2 Real.pi g]
  generalize_proofs
  have h3 : (0 : ℝ) < 2 ^ g := by positivity
  have h4 : (0 : ℝ) < Real.pi ^ g := by positivity
  generalize (2 : ℝ) ^ g = s at *
  generalize Real.pi ^ g = t at *
  field_simp
end GlobalTheory.KeyNormalForm
