-- Prove2me | solution 1 for GlobalTheory.WeightExponents.weight_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:26:15.660647+00:00
-- url     : https://prove2.me/submissions/e1060f91-00ca-40ba-b137-175c2f006211

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Theorems.hex_aa.hex_6c.Thm_GlobalTheory_WeightExponents_tauEmb_injective
import Theorems.hex_35.hex_af.Thm_GlobalTheory_WeightExponents_not_inPsi_conj
import Theorems.hex_ed.hex_b8.Thm_GlobalTheory_WeightExponents_wtA_tauEmb
import Theorems.hex_ac.hex_7b.Thm_GlobalTheory_WeightExponents_wtA_conj
import Theorems.hex_6c.hex_cb.Thm_GlobalTheory_WeightExponents_DF_wtA
import Theorems.hex_1c.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_inPsi_or
import Theorems.hex_f8.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_exists_tau_of_inPsi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
noncomputable section
open GlobalTheory GlobalTheory.WeightExponents
namespace GlobalTheory.WeightExponents
theorem _root_.solution : ∀ (D : D7) (Q : Par D), Q.Pins → ∀ j, InR D j → ∀ w : WeightFamilies.Wt D j, DF (Q.Dw j) (wtA w) = WeightAlgebra.DF w ∧ Function.Injective (DV.tauEmb D) ∧ (∀ τ, InPsi Q.H τ ↔ ∃ t, τ = DV.tauEmb D t) ∧ (∀ τ, ¬ InPsi Q.H τ ↔ ∃ t, τ = ComplexEmbedding.conjugate (DV.tauEmb D t)) ∧ ∀ t i, wtA w (DV.tauEmb D t, i) = ext0 (w.aP t) i ∧ wtA w (ComplexEmbedding.conjugate (DV.tauEmb D t), i) = ext0 (w.aM t) i := by
  intro D Q hQ j hj w
  have hΨ : ∀ τ, InPsi Q.H τ ↔ ∃ t, τ = DV.tauEmb D t := fun τ =>
    ⟨ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.exists_tau_of_inPsi Q hQ.1 τ, by rintro ⟨t, rfl⟩; exact hQ.1.2.2.2 t⟩
  refine ⟨DF_wtA hQ hj w, tauEmb_injective D, hΨ, fun τ => ⟨fun h => ?_, ?_⟩,
    fun t i => ⟨wtA_tauEmb hQ.1 w t i, wtA_conj hQ.1 w t i⟩⟩
  · obtain ⟨t, ht⟩ := (hΨ _).1 ((ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.inPsi_or Q.H τ).resolve_left h)
    exact ⟨t, by rw [← ht, ComplexEmbedding.involutive_conjugate _ τ]⟩
  · rintro ⟨t, rfl⟩
    exact not_inPsi_conj hQ.1 t
end GlobalTheory.WeightExponents
