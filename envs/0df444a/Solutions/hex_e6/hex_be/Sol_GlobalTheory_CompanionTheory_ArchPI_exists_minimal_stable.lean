-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchPI.exists_minimal_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:22:56.223011+00:00
-- url     : https://prove2.me/submissions/47ec9f33-7c9a-4379-b5db-6349b6fb883f

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
variable {K : Type} [Group K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.ArchPI
theorem _root_.solution (σ : K →* (H →L[ℂ] H)) (S₀ : Submodule ℂ H) [FiniteDimensional ℂ S₀] (h0 : S₀ ≠ ⊥)
    (hS₀ : ∀ k, ∀ x ∈ S₀, σ k x ∈ S₀) :
    ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧ S ≠ ⊥ ∧ (∀ k, ∀ x ∈ S, σ k x ∈ S) ∧
      ∀ T : Submodule ℂ H, T ≤ S → (∀ k, ∀ x ∈ T, σ k x ∈ T) → T = ⊥ ∨ T = S := by
  obtain ⟨S, ⟨hle, hne, hst⟩, hmin⟩ := (measure fun T : Submodule ℂ H => Module.finrank ℂ T).wf.has_min
    {T | T ≤ S₀ ∧ T ≠ ⊥ ∧ ∀ k, ∀ x ∈ T, σ k x ∈ T} ⟨S₀, le_rfl, h0, hS₀⟩
  haveI : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hle
  refine ⟨S, inferInstance, hne, hst, fun T hT hTs => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hmin T ⟨hT.trans hle, hcon.1, hTs⟩ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hT hcon.2))
end GlobalTheory.CompanionTheory.ArchPI
