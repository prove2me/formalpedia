-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_openNormal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:21.958764+00:00
-- url     : https://prove2.me/submissions/5d07b915-b93d-4f4c-a2d4-35b2afd60ef8

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {K : Subgroup Γ} {U : Subgroup K}
    (hU : IsOpen (U : Set K)) :
    ∃ H : Subgroup Γ, H.Normal ∧ IsOpen (H : Set Γ) ∧ ∀ σ : K, σ.1 ∈ H → σ ∈ U := by
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : Γ) ∈ V := by
    have : (1 : K) ∈ (U : Set K) := U.one_mem
    rw [← hVU] at this
    exact this
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  refine ⟨H.toSubgroup, H.isNormal', H.isOpen, fun σ hσ => ?_⟩
  have h2 : σ ∈ (U : Set K) := by
    rw [← hVU]
    exact hH hσ
  exact h2
end GlobalTheory.TameQuot
