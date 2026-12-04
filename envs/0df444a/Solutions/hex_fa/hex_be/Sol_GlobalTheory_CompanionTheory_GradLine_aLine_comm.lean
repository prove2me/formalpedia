-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GradLine.aLine_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:26:21.780144+00:00
-- url     : https://prove2.me/submissions/cb834240-b519-46b8-8c06-f699278bfb19

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Theorems.hex_e1.hex_00.Thm_GlobalTheory_CompanionTheory_GradLine_commute_A
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_GradLine_keeps_of_mem
import Theorems.hex_88.hex_c4.Thm_GlobalTheory_CompanionTheory_GradLine_keepsH_of_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right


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
theorem _root_.solution (hG : IsGrad ε A) (t : ℝ) {m : Formalism.REAL.UJ ε} (hm : m ∈ flagM ε (W A)) :
    m * aLine hG t = aLine hG t * m := by
  have hc : Commute (uMat m) ((t : ℂ) • A) :=
    Commute.smul_right (commute_A hG (keeps_of_mem hm) (keepsH_of_mem hm)) _
  refine Subtype.ext (Units.ext ?_)
  show uMat m * eT A t = eT A t * uMat m
  open scoped Matrix.Norms.Operator in
  exact hc.exp_right
end GlobalTheory.CompanionTheory.GradLine
