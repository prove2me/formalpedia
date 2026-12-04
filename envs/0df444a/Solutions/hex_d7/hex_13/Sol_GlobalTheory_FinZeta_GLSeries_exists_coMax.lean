-- Prove2me | solution 1 for GlobalTheory.FinZeta.GLSeries.exists_coMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:21.052719+00:00
-- url     : https://prove2.me/submissions/2a1fb8ad-ab7a-4e3c-923b-8eb25746bf8f

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGL
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsDedekindDomain NumberField Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LocGL GlobalTheory.LGrp GlobalTheory.SplitWeil
open scoped Pointwise
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.GLSeries
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FinZeta.GLSeries
theorem _root_.solution (σ : Representation ℂ G V) {y : V} (hy : y ≠ 0) :
    ∃ M : Submodule ℂ V, (∀ g, ∀ v ∈ M, σ g v ∈ M) ∧ y ∉ M ∧
      ∀ M' : Submodule ℂ V, M ≤ M' → (∀ g, ∀ v ∈ M', σ g v ∈ M') → y ∉ M' → M' = M := by
  let s : Set (Submodule ℂ V) := {U | (∀ g, ∀ v ∈ U, σ g v ∈ U) ∧ y ∉ U}
  have h0 : (⊥ : Submodule ℂ V) ∈ s := ⟨fun g v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero], by rwa [Submodule.mem_bot]⟩
  have ih : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ z ∈ c, ∃ ub ∈ s, ∀ u ∈ c, u ≤ ub := by
    intro c hcs hc z hz
    refine ⟨sSup c, ⟨fun g v hv => ?_, fun hmem => ?_⟩, fun u hu => le_sSup hu⟩
    · rw [Submodule.mem_sSup_of_directed ⟨z, hz⟩ hc.directedOn] at hv ⊢
      obtain ⟨u, hu, hvu⟩ := hv
      exact ⟨u, hu, (hcs hu).1 g v hvu⟩
    · rw [Submodule.mem_sSup_of_directed ⟨z, hz⟩ hc.directedOn] at hmem
      obtain ⟨u, hu, hyu⟩ := hmem
      exact (hcs hu).2 hyu
  obtain ⟨U, -, hU⟩ := zorn_le_nonempty₀ s ih ⊥ h0
  exact ⟨U, hU.prop.1, hU.prop.2, fun U' hle h1 h2 => (hU.eq_of_le ⟨h1, h2⟩ hle).symm⟩
end GlobalTheory.FinZeta.GLSeries
