-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:17:40.848086+00:00
-- url     : https://prove2.me/submissions/06869247-db20-426a-acd9-5a5c5f535efe

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Theorems.hex_b8.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_exists_join_lift
import Theorems.hex_37.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_rename_mem
import Theorems.hex_18.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_mem_map
import Theorems.hex_21.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_charZero_of
import Theorems.hex_0b.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_joinInl_injective
import Theorems.hex_15.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_isMultiHomog_rename_inl
import Theorems.hex_f0.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isArithVar_of_isAlgebraic_image
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_X
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_25.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_blockFnField_eq_top_6837b8680a0f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_one homog_zero homog_mul homog_add homog_neg homog_X aeval_scale
  mem_mCoordIdeal_of_aeval_eq_zero)
namespace GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M R : RootModel Ψ N) (i : R.Ω →+* M.Ω),
    IsArithVar (mCoordIdeal (joinOf M R i)) (dimFl Ψ N + 1) ∧ Birational (joinOf M R i) ∧
    (∀ (L : Type) [Field L], ∀ z ∈ ptsOver L (mCoordIdeal (joinOf M R i)),
      (fun p => z (joinInl M.ι R.ι p)) ∈ ptsOver L M.P ∧ (fun p => z (joinInr M.ι R.ι p)) ∈ ptsOver L R.P) ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L], ∀ w ∈ ptsOver L M.P,
      ∃ z ∈ ptsOver L (mCoordIdeal (joinOf M R i)), (fun p => z (joinInl M.ι R.ι p)) = w := by
  intro Ψ _ _ N M R i
  obtain ⟨cM, hcM⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField.nonzero_of_relevant M.y M.arith.2.1.2.2
  obtain ⟨cR, hcR⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.CoordArithOfFnField.nonzero_of_relevant R.y R.arith.2.1.2.2
  have hb : ∀ k, ∃ q, (fun p => i (R.y p)) ⟨k, q⟩ ≠ 0 := fun k =>
    ⟨cR k, (map_ne_zero i).mpr (hcR k)⟩
  haveI : CharZero M.Ω := charZero_of M.arith.2.2.1
  have eL : joinOf M R i ∘ joinInl M.ι R.ι = M.y := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hblock : ReciprocityTheory.ChartRestriction.G.AI.I1.IsBlockMap (Sum.inl : M.K → M.K ⊕ R.K) (joinInl M.ι R.ι) := by
      refine ⟨Sum.inl_injective, joinInl_injective, fun _ => rfl, ?_⟩
      rintro ⟨_, q⟩ ⟨k, rfl⟩
      exact ⟨⟨k, q⟩, rfl⟩
    have hnz : ∀ k, ∃ q, joinOf M R i ⟨k, q⟩ ≠ 0 := by
      intro k
      cases k with
      | inl k => exact ⟨cM k, hcM k⟩
      | inr k => exact hb k
    have htop := GroundTheory.Heights₂.Heights.HilbertSamuel.PullFormsGeneric.blockFnField_eq_top cM hcM M.birational
    refine isArithVar_of_isAlgebraic_image _ _ _ _ Sum.inl (joinInl M.ι R.ι) M.Ω (joinOf M R i) _ hblock hnz
      (by rw [eL]; exact M.arith) fun t _ => ?_
    rw [eL]
    exact isAlgebraic_algebraMap (⟨t, htop ▸ IntermediateField.mem_top⟩ : ReciprocityTheory.ChartRestriction.G.AI.I4.blockFnField M.y)
  · intro s
    obtain ⟨d, g, h, hg, hh, hn, he⟩ := M.birational s
    refine ⟨Sum.elim d 0, rename (joinInl M.ι R.ι) g, rename (joinInl M.ι R.ι) h, isMultiHomog_rename_inl hg,
      isMultiHomog_rename_inl hh, ?_, ?_⟩
    · rw [aeval_rename, eL]
      exact hn
    · rw [aeval_rename, aeval_rename, eL]
      exact he
  · intro L _ z hz
    refine ⟨⟨fun k => hz.1 (Sum.inl k), fun f hf => ?_⟩, ⟨fun k => hz.1 (Sum.inr k), fun f hf => ?_⟩⟩
    · have h1 := hz.2 _ (rename_mem (κ := Sum.inl) (v := joinInl M.ι R.ι) (fun _ => rfl) (joinOf M R i) (f := f) hf)
      rw [aeval_rename] at h1
      exact h1
    · have h1 := hz.2 _ (rename_mem (κ := Sum.inr) (v := joinInr M.ι R.ι) (fun _ => rfl) (joinOf M R i) (f := f)
        (mem_map i R.y hf))
      rw [aeval_rename] at h1
      exact h1
  · intro L _ _ w hw
    exact exists_join_lift M.y (fun p => i (R.y p)) hb w hw
end GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
