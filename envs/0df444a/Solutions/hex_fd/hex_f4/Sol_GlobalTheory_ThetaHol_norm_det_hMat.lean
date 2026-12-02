-- Prove2me | solution 1 for GlobalTheory.ThetaHol.norm_det_hMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:07:45.992848+00:00
-- url     : https://prove2.me/submissions/b1d27d85-3316-4797-88db-10bc8ae9fc04

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_8c.hex_b1.Thm_GlobalTheory_ThFr_det_Hm_of_isOrtho
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_ThFr_det_im_tauMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r} {g : ℕ} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
  (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ThetaHol
theorem _root_.solution (hs : IsSympl X bas) {x : Frame X.Ψ r} (ho : X.IsOrtho x) :
    √(2 ^ g * ((tauMat X bas idx x).map Complex.im).det) =
      √(2 ^ g / ∏ τ, X.c τ ^ r) * ‖(hMat X bas idx x).det‖ := by
  rw [det_im_tauMat idx hs (mem_dom_of_isOrtho ho), det_Hm_of_isOrtho idx hs ho, ofReal_re,
    mul_div_assoc', mul_div_right_comm, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
end GlobalTheory.ThetaHol
