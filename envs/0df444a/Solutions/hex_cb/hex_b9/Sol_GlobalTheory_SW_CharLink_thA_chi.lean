-- Prove2me | solution 1 for GlobalTheory.SW.CharLink.thA_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:44.075712+00:00
-- url     : https://prove2.me/submissions/cca84d25-4083-476b-945a-ce51cbc96d0b

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_SW_CharLink_thS_chi
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r q0 : ℕ} {X : Data E r}
  (hr : X.p0 + q0 = r) {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.CharLink
theorem _root_.solution (hs : IsSympl X bas) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (a b : Fin n → Fin g → ℚ)
    (z : Fin n → Fin g → ℂ) :
    thA X bas idx (chi a b) x z = (hMat X bas idx x).det ^ (n / 2) *
      ∏ k, canFn X bas idx (fun i => (a k i : ℝ)) (fun i => (b k i : ℝ)) x (z k) := by
  rw [thA, thS_chi a b (tauMat_im_posDef idx hs hx), Finset.mul_sum, Complex.exp_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  rfl
end GlobalTheory.SW.CharLink
