-- Prove2me | solution 1 for UpperTheory.exists_subbundle_cokernel_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:59.128575+00:00
-- url     : https://prove2.me/submissions/b999a74a-f0a1-4ac5-9860-a304a74d822b

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_05.hex_b3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSubbundleCokernelFrame
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_86.hex_88.Thm_GlobalTheory_VB_isFrame_iff
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_f2.hex_e1.Thm_P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)
private theorem UpperTheory.frame_defines_endomorphism {X : Scheme.{0}} {E : X.Modules} {ι : Type} [Fintype ι]
    {e : ι → Γ(E, ⊤)} (he : IsFrame e) (q : ι → Γ(E, ⊤)) :
    ∃ p : E ⟶ E, ∀ j, p.app ⊤ (e j) = q j := by
  refine ⟨LB.homOfLinear (fun V => (he.basis (le_top : V ≤ ⊤)).constr ℕ
    (fun j => resM E (le_top : V ≤ ⊤) (q j))) ?_, fun j => ?_⟩
  · intro V W h s
    have key (V : X.Opens) (j : ι) : (he.basis (le_top : V ≤ ⊤)).constr ℕ
        (fun j => resM E (le_top : V ≤ ⊤) (q j)) (resM E le_top (e j)) = resM E le_top (q j) := by
      rw [← he.basis_apply, Module.Basis.constr_basis]
    obtain ⟨c, rfl⟩ := (he V le_top).2 s
    change (he.basis (le_top : W ≤ ⊤)).constr ℕ (fun j => resM E (le_top : W ≤ ⊤) (q j)) (resM E h _) =
      resM E h _
    simp only [Fintype.linearCombination_apply, map_sum, Twist.resM_smul, Twist.resM_resM,
      map_smul, key]
  · rw [LB.homOfLinear_app]
    have := (he.basis (le_top : (⊤ : X.Opens) ≤ ⊤)).constr_basis ℕ
      (fun j => resM E (le_top : (⊤ : X.Opens) ≤ ⊤) (q j)) j
    rwa [he.basis_apply, Twist.resM_self, Twist.resM_self] at this
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)
namespace UpperTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) (E : X.Modules) (m r : ℕ) (e : Fin m ⊕ Fin r → Γ(E, ⊤)) (a : Fin m → Fin r → Γ(X, ⊤)),
        IsFrame e → ∃ N : GlobalTheory.VB.Sub E, IsFrame (fun k => (cokernel.π N.incl).app ⊤ (e (Sum.inr k))) ∧
          ∀ i, (cokernel.π N.incl).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π N.incl).app ⊤ (e (Sum.inr k)) := by
  intro X E m r e a he
  obtain ⟨p, hp⟩ := UpperTheory.frame_defines_endomorphism he
    (Sum.elim (fun i => ∑ k, a i k • e (Sum.inr k)) (fun k => e (Sum.inr k)))
  have hr (k : Fin r) : p.app ⊤ (e (Sum.inr k)) = e (Sum.inr k) := hp _
  have hl (i : Fin m) : p.app ⊤ (e (Sum.inl i)) = ∑ k, a i k • e (Sum.inr k) := hp _
  have hz (V : X.Opens) (s : Γ(E, V)) :
      (cokernel.π (Sub.ker p).incl).app V s = 0 ↔ p.app V s = 0 :=
    (Sub.ker p).cokernel_π_app_eq_zero_iff
  have h2 (i : Fin m) : (cokernel.π (Sub.ker p).incl).app ⊤ (e (Sum.inl i)) =
      ∑ k, a i k • (cokernel.π (Sub.ker p).incl).app ⊤ (e (Sum.inr k)) := by
    simp only [← Scheme.Modules.Hom.app_smul]
    rw [← map_sum, ← sub_eq_zero, ← map_sub, hz, map_sub, hl, map_sum]
    simp only [Scheme.Modules.Hom.app_smul, hr, sub_self]
  refine ⟨Sub.ker p, ?_, h2⟩
  have hgen (V : X.Opens) (h : V ≤ ⊤) (s : Γ(E, V)) : (cokernel.π (Sub.ker p).incl).app V s ∈
      Submodule.span Γ(X, V) (Set.range fun k =>
        resM _ h ((cokernel.π (Sub.ker p).incl).app ⊤ (e (Sum.inr k)))) := by
    obtain ⟨c, rfl⟩ := (he V h).2 s
    rw [Fintype.linearCombination_apply, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Scheme.Modules.Hom.app_smul, Twist.app_resM]
    refine Submodule.smul_mem _ _ ?_
    rcases j with i | k
    · rw [h2, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [Twist.resM_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨k, rfl⟩
  have hpp (V : X.Opens) (s : Γ(E, V)) : p.app V (p.app V s) = p.app V s := by
    obtain ⟨c, rfl⟩ := (he V le_top).2 s
    simp only [Fintype.linearCombination_apply, map_sum, Scheme.Modules.Hom.app_smul,
      Twist.app_resM]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with i | k
    · simp only [hl, map_sum, Scheme.Modules.Hom.app_smul, hr]
    · simp only [hr]
  have h0 : (Sub.ker p).incl ≫ p = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun V => ?_
    ext s
    exact (QCoh.app_app _ _ V s).symm.trans ((Sub.ker p).incl_app_mem s)
  have h1 : cokernel.desc _ p h0 ≫ cokernel.π (Sub.ker p).incl = 𝟙 _ := by
    rw [← cancel_epi (cokernel.π (Sub.ker p).incl), cokernel.π_desc_assoc, Category.comp_id]
    refine Scheme.Modules.hom_ext _ _ fun V => ?_
    ext s
    refine (QCoh.app_app _ _ V s).symm.trans ?_
    change _ = (cokernel.π (Sub.ker p).incl).app V s
    rw [← sub_eq_zero, ← map_sub, hz, map_sub, hpp, sub_self]
  refine isFrame_iff.2 fun V h => ⟨?_, fun t _ => ?_⟩
  · have hli := ((isFrame_iff.1 he V h).1).comp Sum.inr Sum.inr_injective
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    simp only [← Twist.app_resM, ← Scheme.Modules.Hom.app_smul] at hc
    rw [← map_sum, hz, map_sum] at hc
    simpa only [Scheme.Modules.Hom.app_smul, Twist.app_resM, hr, Function.comp_apply] using hc
  · have := hgen V h ((cokernel.desc _ p h0).app V t)
    rwa [QCoh.app_app, h1] at this
end UpperTheory
