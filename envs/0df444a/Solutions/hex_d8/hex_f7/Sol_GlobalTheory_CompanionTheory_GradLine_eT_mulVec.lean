-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GradLine.eT_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:57:54.776793+00:00
-- url     : https://prove2.me/submissions/0dcfeae1-4113-46e2-80b3-d56c76ebc06a

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Theorems.hex_fa.hex_05.Thm_GlobalTheory_CompanionTheory_GradLine_A_mulVec_of_mem
import Theorems.hex_32.hex_23.Thm_GlobalTheory_CompanionTheory_GradLine_exp_mulVec_of_eigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradLine
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S GlobalTheory.CompanionTheory.GradFlag
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.GradLine
theorem _root_.solution (h3 : A * A * A = A) {y : Fin n → ℂ} (hy : y ∈ Vm A) (t : ℝ) :
    eT A t *ᵥ y = ((Real.exp (-t) : ℝ) : ℂ) • y := by
  have h : ((t : ℂ) • A) *ᵥ y = (-(t : ℂ)) • y := by
    rw [smul_mulVec, A_mulVec_of_mem h3 hy, smul_neg, neg_smul]
  rw [eT, exp_mulVec_of_eigen h]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.GradLine
