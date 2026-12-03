-- Prove2me | solution 1 for PI.ScalarPairDr.W.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:21.237268+00:00
-- url     : https://prove2.me/submissions/e6202414-fe95-4561-90b8-95c8b59b0062

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Theorems.hex_00.hex_d9.Thm_PI_ScalarPairDr_W_UUE_eq
import Theorems.hex_b8.hex_59.Thm_PI_ScalarPairDr_W_mem_ThPairs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_e6.hex_21.Thm_PI_PairCorankPos_W_linIndep
import Theorems.hex_f4.hex_be.Thm_PI_ScalarPairDr_W_Dr_zero_of
import Theorems.hex_55.hex_00.Thm_PI_ScalarPairDr_W_X_le_orth_Xplus
import Theorems.hex_33.hex_b6.Thm_PI_ScalarPairDr_W_eq_zero_of_orth
import Theorems.hex_22.hex_2e.Thm_PI_ScalarPairDr_W_exists_b
import Theorems.hex_74.hex_8b.Thm_PI_ScalarPairDr_W_finrank_orth
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_13.hex_f5.Thm_PI_ScalarPairDr_W_hT_add_left
import Theorems.hex_ad.hex_c1.Thm_PI_ScalarPairDr_W_hT_sub_left
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E}
namespace PI.ScalarPairDr.W
theorem _root_.solution (k : ℕ) (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V)
    (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z)
    (hX : Xsp F ≤ spanE S (XLam Λ F)) (hX' : Xsp F' ≤ spanE S (XLam Λ F'))
    (hX'' : Xsp F'' ≤ spanE S (XLam Λ F''))
    (hn : finrank E S.V = k + 2 * r + 1) (hT : T ≠ 0)
    (hG' : Gval F F' ≠ 0) (hG'' : Gval F F'' ≠ 0)
    (hs : s0 Λ F F' F'' β k = 1) (hsc : IsScalar Λ F F' F'' β) :
    Dr F F' = 0 ↔ Dr F F'' = 0 := by
  have hU1 := UUE_eq Λ F F' hz hz' hX hX'
  have hU2 := UUE_eq Λ F F'' hz hz'' hX hX''
  have hd1 : finrank E (UUE Λ F F') = 2 * r + 2 := by
    rw [hU1, finrank_span_eq_card (PI.PairCorankPos.W.linIndep F.fl F'.fl hG')]
    simp
    omega
  have hd2 : finrank E (UUE Λ F F'') = 2 * r + 2 := by
    rw [hU2, finrank_span_eq_card (PI.PairCorankPos.W.linIndep F.fl F''.fl hG'')]
    simp
    omega
  have hH1 : finrank E (Hp Λ F F') + 1 = k := by
    have := finrank_orth S (UUE Λ F F')
    rw [Hp]
    omega
  have hH2 : finrank E (Hp Λ F F'') + 1 = k := by
    have := finrank_orth S (UUE Λ F F'')
    rw [Hp]
    omega
  have hTh : finrank E (Th Λ F F' F'' β) + 1 = k := by
    unfold s0 at hs
    omega

  have hThle : Th Λ F F' F'' β ≤ Hp Λ F F' := by
    rintro x ⟨p, hp, rfl⟩
    exact ((mem_ThPairs Λ F F' F'' β p).1 hp).1
  have hTheq : Th Λ F F' F'' β = Hp Λ F F' :=
    Submodule.eq_of_le_of_finrank_eq hThle (by omega)

  have hTh''le : Th'' Λ F F' F'' β ≤ Hp Λ F F'' := by
    rintro x ⟨p, hp, rfl⟩
    exact ((mem_ThPairs Λ F F' F'' β p).1 hp).2.1
  have hTh''eq : Th'' Λ F F' F'' β = Hp Λ F F'' := by
    refine Submodule.eq_of_le_of_finrank_eq hTh''le ?_
    let f := (LinearMap.snd E S.V S.V).comp (ThPairs Λ F F' F'' β).subtype
    have hker : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro p hp
      have hm := (mem_ThPairs Λ F F' F'' β p.1).1 p.2
      have h2 : p.1.2 = 0 := hp
      have hx1 : p.1.1 ∈ F.fl.X := by
        have := hm.2.2.1
        rwa [h2, sub_zero] at this
      have h1 : p.1.1 = 0 := by
        refine eq_zero_of_orth F.fl F'.fl hG' hx1 fun b => ?_
        have hm1 := hm.1
        rw [Hp, mem_orth] at hm1
        exact hm1 _ (by rw [hU1]; exact Submodule.subset_span ⟨Sum.inr b, rfl⟩)
      exact Subtype.ext (Prod.ext h1 h2)
    have hrange : LinearMap.range f = Th'' Λ F F' F'' β := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hker, hrange, finrank_bot] at h1
    have h2 : finrank E (Th Λ F F' F'' β) ≤ finrank E (ThPairs Λ F F' F'' β) :=
      Submodule.finrank_map_le _ _
    have h3 := Submodule.finrank_mono hTh''le
    omega

  have key : ∀ y ∈ Ylift Λ F F', y ∈ Ylift Λ F F'' →
      (SgRel F F' y 0 1 0 ↔ SgRel F F'' y 0 1 0) := fun y h1 h2 =>
    hsc y h1 y h2 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) (by simp)
      (by simp) 1 0
  have hzX : ∀ x ∈ Xsp F, S.hT F.fl.z x = 0 := fun x hx =>
    (mem_orth S).1 (X_le_orth_Xplus F.fl hx) _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have heX : ∀ x ∈ Xsp F, ∀ a, S.hT (F.fl.e a) x = 0 := fun x hx a =>
    (mem_orth S).1 (X_le_orth_Xplus F.fl hx) _ (Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩))

  have hyo : ∀ b : S.V, (∀ a, S.hT (F.fl.e a) b = 0) → S.hT F.fl.z b = T →
      F.fl.z + b ∈ orth S (Xplus F) := by
    intro b hbe hbz
    rw [Xplus, mem_orth_Xplus]
    refine ⟨fun a => ?_, ?_⟩
    · rw [map_add, F.fl.z_orth a, hbe a, add_zero]
    · rw [map_add, F.fl.z_norm, hbz, neg_add_cancel]

  have hconcl : ∀ (F₂ : LFlag S r T'), F₂.zt = F₂.fl.z → ∀ b x x₂ : S.V, (∀ a, S.hT (F.fl.e a) b = 0) →
      S.hT F.fl.z b = T → x ∈ Xsp F → x₂ ∈ Xsp F₂ →
      F.fl.z + b - 0 = ((1 : E) • F.zt + x) + ((0 : E) • F₂.zt + x₂) → Dl F.fl F₂.fl r = 0 := by
    intro F₂ _ b x x₂ hbe hbz hx hx₂ heq
    rw [hz, one_smul, zero_smul, zero_add, sub_zero] at heq
    have hx₂e : x₂ = b - x := by
      calc x₂ = (F.fl.z + x + x₂) - F.fl.z - x := by abel
        _ = (F.fl.z + b) - F.fl.z - x := by rw [heq]
        _ = b - x := by abel
    have hx₂z : S.hT F.fl.z x₂ = T := by rw [hx₂e, map_sub, hbz, hzX x hx, sub_zero]
    refine Dr_zero_of F.fl F₂.fl hx₂ ?_ fun a => ?_
    · rintro rfl
      rw [map_zero] at hx₂z
      exact hT hx₂z.symm
    · rw [hx₂e, map_sub, hbe a, heX x hx a, sub_zero]
  constructor
  ·
    intro hD
    obtain ⟨b, hbX, hbe, hbz⟩ := exists_b F.fl F'.fl hG' hD
    have hyU1 : F.fl.z + b ∈ UUE Λ F F' := by
      rw [hU1]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inl (Fin.last r), by simp [fvec_last]⟩) ?_
      have hXs : F'.fl.X ≤ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
        rw [FlagG.X, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr (Fin.castSucc a), by simp [fvec_castSucc]⟩
      exact hXs hbX
    have hyU2 : F.fl.z + b ∈ UUE Λ F F'' := by
      rw [← orth_orth S (UUE Λ F F''), mem_orth]
      intro v hv
      have hv' : v ∈ Th'' Λ F F' F'' β := by rw [hTh''eq]; exact hv
      obtain ⟨p, hp, rfl⟩ := hv'
      have hm := (mem_ThPairs Λ F F' F'' β p).1 hp
      have e1 : S.hT p.1 (F.fl.z + b) = 0 := by
        have := (mem_orth S).1 hm.1 _ hyU1
        rw [hT_swap, this, star_zero]
      have e2 : S.hT (p.1 - p.2) (F.fl.z + b) = 0 :=
        (mem_orth S).1 (hyo b hbe hbz) _ (Submodule.mem_sup_left hm.2.2.1)
      have : p.2 = p.1 - (p.1 - p.2) := by abel
      show S.hT p.2 (F.fl.z + b) = 0
      rw [this, hT_sub_left, e1, e2, sub_zero]
    have hsg : SgRel F F' (F.fl.z + b) 0 1 0 :=
      ⟨0, Submodule.zero_mem _, b, hbX, by rw [hz]; simp⟩
    obtain ⟨x, hx, x₂, hx₂, heq⟩ := (key _ ⟨hyU1, hyo b hbe hbz⟩ ⟨hyU2, hyo b hbe hbz⟩).1 hsg
    exact hconcl F'' hz'' b x x₂ hbe hbz hx hx₂ heq
  ·
    intro hD
    obtain ⟨b, hbX, hbe, hbz⟩ := exists_b F.fl F''.fl hG'' hD
    have hyU2 : F.fl.z + b ∈ UUE Λ F F'' := by
      rw [hU2]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inl (Fin.last r), by simp [fvec_last]⟩) ?_
      have hXs : F''.fl.X ≤ Submodule.span E (Set.range (Sum.elim F.fl.fvec F''.fl.fvec)) := by
        rw [FlagG.X, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr (Fin.castSucc a), by simp [fvec_castSucc]⟩
      exact hXs hbX
    have hyU1 : F.fl.z + b ∈ UUE Λ F F' := by
      rw [← orth_orth S (UUE Λ F F'), mem_orth]
      intro v hv
      have hv' : v ∈ Th Λ F F' F'' β := by rw [hTheq]; exact hv
      obtain ⟨p, hp, rfl⟩ := hv'
      have hm := (mem_ThPairs Λ F F' F'' β p).1 hp
      have e1 : S.hT p.2 (F.fl.z + b) = 0 := by
        have := (mem_orth S).1 hm.2.1 _ hyU2
        rw [hT_swap, this, star_zero]
      have e2 : S.hT (p.1 - p.2) (F.fl.z + b) = 0 :=
        (mem_orth S).1 (hyo b hbe hbz) _ (Submodule.mem_sup_left hm.2.2.1)
      have : p.1 = (p.1 - p.2) + p.2 := by abel
      show S.hT p.1 (F.fl.z + b) = 0
      rw [this, hT_add_left, e1, e2, add_zero]
    have hsg : SgRel F F'' (F.fl.z + b) 0 1 0 :=
      ⟨0, Submodule.zero_mem _, b, hbX, by rw [hz]; simp⟩
    obtain ⟨x, hx, x₂, hx₂, heq⟩ := (key _ ⟨hyU1, hyo b hbe hbz⟩ ⟨hyU2, hyo b hbe hbz⟩).2 hsg
    exact hconcl F' hz' b x x₂ hbe hbz hx hx₂ heq
end PI.ScalarPairDr.W
