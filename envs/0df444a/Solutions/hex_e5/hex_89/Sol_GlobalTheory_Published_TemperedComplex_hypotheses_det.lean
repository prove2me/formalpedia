-- Prove2me | solution 1 for GlobalTheory.Published.TemperedComplex.hypotheses_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:52:56.355839+00:00
-- url     : https://prove2.me/submissions/2e848089-8b78-4b5c-bec5-2dc25e7a2597

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
import Theorems.hex_31.hex_52.Thm_GlobalTheory_Published_TemperedComplex_isClosed_glPart
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_FlagLeviGroup_continuous_uMat
import Theorems.hex_22.hex_7b.Thm_GlobalTheory_FlagMeas_Model_isIsotropicFlag_unitary_one_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_37.hex_da.Thm_GlobalTheory_GKModule_isURepOn_det
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_LeviFactor_Model_neg_mem_generalLinearPart_unitary_one_one
import Theorems.hex_d8.hex_7b.Thm_GlobalTheory_LeviFactor_Model_neg_notMem_specialLinearPart_unitary_one_one
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_LeviFactor_glPart_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.FlagMeas.Model
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedComplex
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published.TemperedComplex
theorem _root_.solution : IsIsoFlag e2 (fun _ => 1) W2 ∧ glPart e2 W2 ≠ ⊥ ∧
    IsURepOn (mats (glPart e2 W2)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
    IsIrredOn (mats (glPart e2 W2)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
    ∃ ν : Measure (glPart e2 W2), ν.IsHaarMeasure ∧ ∀ v w : ℂ, ∀ r : ℝ, 0 < r →
      Integrable (fun g : glPart e2 W2 => ‖⟪v, ((uMat g.1).det • (1 : ℂ →L[ℂ] ℂ)) w⟫_ℂ‖ ^ (2 + r)) ν := by
  have hW : IsIsoFlag e2 (fun _ => 1) W2 := by
    convert isIsotropicFlag_unitary_one_one using 1
    funext i; rw [Subsingleton.elim i 0]; rfl
  have h := isURepOn_det (H := ℂ) e2
  have sub : mats (glPart e2 W2) ⊆ UJset e2 := by
    rintro _ ⟨g, -, rfl⟩; exact g.2
  refine ⟨hW, fun e => ?_, ⟨⟨h.1.1, fun x hx y hy => h.1.2 x (sub hx) y (sub hy)⟩, fun g hg => h.2.1 g (sub hg),
    fun v => (h.2.2 v).mono sub⟩, fun S _ _ => eq_bot_or_eq_top S, ?_⟩
  · have := GlobalTheory.LeviFactor.Model.neg_mem_generalLinearPart_unitary_one_one
    rw [e, Subgroup.mem_bot] at this
    exact GlobalTheory.LeviFactor.Model.neg_notMem_specialLinearPart_unitary_one_one (this ▸ one_mem _)
  · haveI : CompactSpace (glPart e2 W2) := isCompact_iff_compactSpace.1
      ((isCompact_iff_compactSpace.2 (instCompactKG 2 e2)).of_isClosed_subset (isClosed_glPart hW fun _ => le_rfl)
        ((glPart_le W2).trans levi_borel_le_compact))
    refine ⟨Measure.haar, inferInstance, fun v w r hr => ?_⟩
    refine Continuous.integrable_of_hasCompactSupport ?_ (isClosed_tsupport _).isCompact
    refine Continuous.rpow_const (Continuous.norm (continuous_const.inner ?_)) fun _ => Or.inr (by positivity)
    exact (h.2.2 w).comp_continuous (continuous_uMat.comp continuous_subtype_val) fun g => g.1.2
end GlobalTheory.Published.TemperedComplex
