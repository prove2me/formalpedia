-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjointSignNormality.normal_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:13:09.384485+00:00
-- url     : https://prove2.me/submissions/c1c2eef9-05a4-4a49-a730-c59278a92dfc

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_12.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyAdj
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_25.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfSeparatingSmoothL2Maps
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointSignNormality
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin ReciprocityTheory.ChartRestriction.DS
open Formalism.REAL (GlRel qdet)
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace GlobalTheory.CompanionTheory.AdjointSignNormality
theorem _root_.solution {A B : Module.End ℂ M} (hB : ∀ x y : M, inner ℂ (A x) y = inner ℂ x (B y)) (hc : Commute A B)
    (y : M) (h : A (A y) = 0) : A y = 0 := by
  have hn : ∀ z : M, inner ℂ (B z) (B z) = inner ℂ (A z) (A z) := by
    intro z
    have h1 : inner ℂ (A (B z)) z = inner ℂ (B z) (B z) := hB _ _
    have h2 : inner ℂ (A z) (A z) = inner ℂ z (B (A z)) := hB _ _
    have h3 : A (B z) = B (A z) := LinearMap.congr_fun hc.eq z
    rw [← h1, h3, ← inner_conj_symm, ← h2, inner_self_conj]
  have h0 : B (A y) = 0 := by
    have := hn (A y)
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.1 this
  have h1 : inner ℂ (A y) (A y) = (0 : ℂ) := by rw [hB, h0, inner_zero_right]
  exact inner_self_eq_zero.1 h1
end GlobalTheory.CompanionTheory.AdjointSignNormality
