-- Prove2me | solution 1 for UpperTheory.Esk.heights_on_quotient_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:10:54.40569+00:00
-- url     : https://prove2.me/submissions/6f87019f-494f-4d16-81cf-1b81afa8bcff

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_cd.hex_48.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_mk
import Theorems.hex_b9.hex_c2.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_smul
import Theorems.hex_8b.hex_cb.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_smulc
import Theorems.hex_9a.hex_60.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_pos
import Theorems.hex_1a.hex_9c.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_prod
import Theorems.hex_8c.hex_71.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_htY
import Theorems.hex_e1.hex_98.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_lam
import Theorems.hex_92.hex_48.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_lamF
import Theorems.hex_0e.hex_c6.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lam_smul
import Theorems.hex_ad.hex_b1.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fix_conj
import Theorems.hex_82.hex_db.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lamF_smul
import Theorems.hex_88.hex_bb.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_bounded
import Theorems.hex_db.hex_bb.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory.Esk.HeightsOnQuotientLemmas
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1a → UpperTheory.Esk.E0d := by
  intro _ F I Gf _ _ _ D hA
  refine ⟨fun s hs z x => htY_mk D hA s hs z x, fun s hs γ y => htY_smul D hA s hs γ y,
    fun s hs c hc => htY_smulc D hA s hs c hc, fun s hs y => htY_pos D hA s hs y,
    fun s s' hd y => htY_prod D hA s s' hd y, fun s => meas_htY D hA s,
    fun T => ⟨meas_lam D hA T, fun δ y => ⟨fun h => ?_, lam_smul D hA T δ y⟩⟩,
    fun T γ => ⟨meas_lamF D hA T γ, fun δ y => ⟨fun h => ?_, lamF_smul D hA T γ δ y⟩⟩,
    fun y => bounded D hA y, fun s hs => row s hs, fun s γ δ => fix_conj s γ δ⟩
  · have := lam_smul D hA T δ⁻¹ _ h
    rwa [inv_smul_smul] at this
  · have := lamF_smul D hA T _ δ⁻¹ _ h
    rwa [inv_smul_smul, show δ⁻¹ * (δ * γ * δ⁻¹) * δ⁻¹⁻¹ = γ by group] at this
end UpperTheory.Esk
