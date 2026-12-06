-- Prove2me | solution 1 for GlobalTheory.TriangularFrames.IsTriangular.deg_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:21.741692+00:00
-- url     : https://prove2.me/submissions/1f6dd0fe-b003-4e0f-ba67-539f98867952

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_35.hex_c5.Thm_GlobalTheory_TriangularFrames_IsTriangular_mem_sub_iff
import Theorems.hex_11.hex_27.Thm_GlobalTheory_TriangularFrames_IsTriangular_repr_eq
import Theorems.hex_08.hex_5b.Thm_GlobalTheory_TriangularFrames_IsTriangular_isVB
import Theorems.hex_af.hex_62.Thm_GlobalTheory_TriangularFrames_IsTriangular_exists_hom
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_QCoh_epi_iff_stalkLinear_surjective
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear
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
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_VB_IsProjCurve_deg_shortExact
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_76.hex_51.Thm_GlobalTheory_VB_Sub_lift_incl
import Theorems.hex_5b.hex_ad.Thm_GlobalTheory_VB_deg_shortExact
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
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
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
namespace GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
private theorem coord_resM_eq_resG_coord {L : LB C} {V W : C.Opens} (h : W ≤ V) (s : Γ(toMod L, V)) (i : L.ι) :
    LB.coord (resM (toMod L) h s) i = resG C (inf_le_inf_right _ h) (LB.coord s i) := by rfl
end GlobalTheory.TriangularFrames
namespace GlobalTheory.TriangularFrames
end GlobalTheory.TriangularFrames
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
namespace GlobalTheory.TriangularFrames
namespace IsTriangular
theorem _root_.solution [DecidableEq α] {k : Type} [Field k] [Algebra k Γ(C, ⊤)]
    [IsIntegral C] (hC : IsProjCurve k C) (H : IsTriangular v rk e g) (hT : ⨆ j, T j = ⊤)
    (hv : ∀ j, IsFrame (v j)) {S : Finset α} {a : α} (haS : a ∉ S) (ha : ∀ b ∈ S, rk b ≤ rk a)
    (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S)
    (hS' : ∀ c ∈ insert a S, ∀ b, rk b < rk c → b ∈ insert a S)
    (u : ∀ j j', Γ(C, T j ⊓ T j')ˣ) (hu : ∀ j j', g a j j' = u j j')
    (hL : LB.IsLB ⟨J, T, u⟩) :
    deg k (sub hv e (insert a S)).toMod = deg k (sub hv e S).toMod + degLB k ⟨J, T, u⟩ := by
  have hsub : ∀ (V : C.Opens) (x : Γ(F, V)), x ∈ (sub hv e S).sec V → x ∈ (sub hv e (insert a S)).sec V :=
    fun V x hx j W h₁ h₂ => Submodule.span_mono
      (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert a S))) (hx j W h₁ h₂)
  let f : (sub hv e S).toMod ⟶ (sub hv e (insert a S)).toMod :=
    (sub hv e (insert a S)).lift (sub hv e S).incl fun V s => hsub V _ ((sub hv e S).incl_app_mem s)
  have hf : f ≫ (sub hv e (insert a S)).incl = (sub hv e S).incl := Sub.lift_incl _ _ _
  have ha' : ∀ b ∈ insert a S, rk b ≤ rk a := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact le_rfl
    · exact ha b hb
  obtain ⟨φ, hφ⟩ := H.exists_hom hv ha' u hu
  have hcoord : ∀ (V : C.Opens) (s : Γ((sub hv e (insert a S)).toMod, V)) (j : J),
      LB.coord (φ.app V s) j = ((hv j).basis (inf_le_right : V ⊓ T j ≤ T j)).repr
        (resM F inf_le_left ((sub hv e (insert a S)).incl.app V s)) (e j a) := by
    intro V s j
    have h0 := hφ V s j (V ⊓ T j) inf_le_left inf_le_right
    rwa [resG_self] at h0
  have hfs : ∀ (V : C.Opens) (s : Γ((sub hv e S).toMod, V)),
      (sub hv e (insert a S)).incl.app V (f.app V s) = (sub hv e S).incl.app V s := by
    intro V s
    have h0 := congrArg (fun m => Scheme.Modules.Hom.app m V) hf
    simp only [Scheme.Modules.Hom.comp_app] at h0
    rw [← h0]
    rfl
  have hzero : f ≫ φ = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun V => ?_
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app]
    ext s j
    change LB.coord (φ.app V (f.app V s)) j = LB.coord (0 : Γ(toMod (⟨J, T, u⟩ : LB C), V)) j
    rw [hcoord, hfs, GlobalTheory.LB.coord_zero]
    have hx := (sub hv e S).incl_app_mem s j (V ⊓ T j) inf_le_left inf_le_right
    refine (mem_spn_iff hv _).1 hx (e j a) fun b hb hba => ?_
    exact haS ((e j).injective hba ▸ hb)
  have hmono : Mono f := mono_of_mono_fac hf
  have hepi : Epi φ := by
    rw [GlobalTheory.QCoh.epi_iff_stalkLinear_surjective]
    intro x t
    obtain ⟨U, hxU, τ, rfl⟩ := (toMod (⟨J, T, u⟩ : LB C)).presheaf.exists_germ_eq t
    obtain ⟨j, hxj⟩ : ∃ j, x ∈ T j := by
      have hx : x ∈ (⨆ j, T j : C.Opens) := by rw [hT]; trivial
      exact TopologicalSpace.Opens.mem_iSup.1 hx
    have hxW : x ∈ U ⊓ T j := ⟨hxU, hxj⟩
    let y0 : Γ(F, U ⊓ T j) := LB.coord τ j • resM F inf_le_right (v j (e j a))
    have hy0 : y0 ∈ (sub hv e (insert a S)).sec (U ⊓ T j) := by
      refine (H.mem_sub_iff hv hS' j inf_le_right).2 ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_insert_self a S, rfl⟩)
    refine ⟨(sub hv e (insert a S)).toMod.presheaf.germ (U ⊓ T j) x hxW
      ((sub hv e (insert a S)).mkSec y0 hy0), ?_⟩
    rw [GlobalTheory.QCoh.stalkLinear_germ, ← (toMod (⟨J, T, u⟩ : LB C)).presheaf.germ_res_apply
      (homOfLE (inf_le_left : U ⊓ T j ≤ U)) x hxW τ]
    congr 1
    refine GlobalTheory.LB.sec_ext fun j' => ?_
    change _ = LB.coord (resM _ (inf_le_left : U ⊓ T j ≤ U) τ) j'
    rw [coord_resM_eq_resG_coord, hcoord, Sub.incl_app_mkSec]
    have hW1 : U ⊓ T j ⊓ T j' ≤ T j' := inf_le_right
    have hW2 : U ⊓ T j ⊓ T j' ≤ T j := inf_le_left.trans inf_le_right
    have hz := hy0 j (U ⊓ T j ⊓ T j') inf_le_left hW2
    have key := H.repr_eq hv ha' j' j hW1 hW2 hz
    rw [hu] at key
    have hrj : ((hv j).basis hW2).repr (resM F inf_le_left y0) (e j a) =
        resG C (inf_le_left : U ⊓ T j ⊓ T j' ≤ U ⊓ T j) (LB.coord τ j) := by
      simp only [y0]
      rw [resM_smul, resM_resM, ← (hv j).basis_apply hW2 (e j a), map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [key, hrj]
    have hc : _ := (GlobalTheory.LB.coord_mem τ : _) j' j
    have hc2 := congrArg (resG C (show U ⊓ T j ⊓ T j' ≤ U ⊓ T j' ⊓ T j from
      le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right))) hc
    rw [map_mul, resG_resG, resG_resG, resG_resG] at hc2
    exact hc2.symm
  have hex : (ShortComplex.mk f φ hzero).Exact := by
    rw [GlobalTheory.QCoh.exact_iff_stalkLinear]
    intro x t
    obtain ⟨U, hxU, y, rfl⟩ := (sub hv e (insert a S)).toMod.presheaf.exists_germ_eq t
    constructor
    · intro hy
      change GlobalTheory.QCoh.stalkLinear φ x _ = 0 at hy
      rw [GlobalTheory.QCoh.stalkLinear_germ] at hy
      have hy' : (toMod (⟨J, T, u⟩ : LB C)).presheaf.germ U x hxU (φ.app U y) =
          (toMod (⟨J, T, u⟩ : LB C)).presheaf.germ U x hxU 0 := by
        rw [hy, map_zero]
      obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq _ x hxU hxU _ _ hy'
      rw [map_zero] at hW
      obtain ⟨j, hxj⟩ : ∃ j, x ∈ T j := by
        have hx : x ∈ (⨆ j, T j : C.Opens) := by rw [hT]; trivial
        exact TopologicalSpace.Opens.mem_iSup.1 hx
      have hWU : W ≤ U := leOfHom iU
      have hW' : W ⊓ T j ≤ U := inf_le_left.trans hWU
      have hφ0 : resM _ hWU (φ.app U y) = 0 := hW
      have hzS : resM F hW' ((sub hv e (insert a S)).incl.app U y) ∈ (sub hv e S).sec (W ⊓ T j) := by
        refine (H.mem_sub_iff hv hS j inf_le_right).2 ?_
        rw [mem_spn_iff hv]
        intro b hb
        have hz' := (sub hv e (insert a S)).incl_app_mem y j (W ⊓ T j) hW' inf_le_right
        by_cases hba : b = e j a
        · subst hba
          have h0 := hφ W (resM _ hWU y) j (W ⊓ T j) inf_le_left inf_le_right
          rw [app_resM, hφ0, GlobalTheory.LB.coord_zero, map_zero, app_resM, resM_resM] at h0
          exact h0.symm
        · refine (mem_spn_iff hv _).1 hz' b fun c hc hcb => ?_
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact hba hcb.symm
          · exact hb c hc hcb
      have hxWj : x ∈ W ⊓ T j := ⟨hxW, hxj⟩
      have hgerm : GlobalTheory.QCoh.stalkLinear f x ((sub hv e S).toMod.presheaf.germ (W ⊓ T j) x hxWj
          ((sub hv e S).mkSec _ hzS)) = (sub hv e (insert a S)).toMod.presheaf.germ U x hxU y := by
        rw [GlobalTheory.QCoh.stalkLinear_germ, ← (sub hv e (insert a S)).toMod.presheaf.germ_res_apply
          (homOfLE hW') x hxWj y]
        congr 1
      exact ⟨_, hgerm⟩
    · rintro ⟨t', ht'⟩
      rw [← ht']
      change GlobalTheory.QCoh.stalkLinear φ x (GlobalTheory.QCoh.stalkLinear f x t') = 0
      rw [← LinearMap.comp_apply, ← GlobalTheory.QCoh.stalkLinear_comp, hzero, GlobalTheory.QCoh.stalkLinear_zero,
        LinearMap.zero_apply]
  have hSE : (ShortComplex.mk f φ hzero).ShortExact := ⟨hex⟩
  haveI : GlobalTheory.QCoh.IsFiniteQC (sub hv e S).toMod := (H.isVB hT hv hS).isFiniteQC
  haveI : GlobalTheory.QCoh.IsFiniteQC (sub hv e (insert a S)).toMod := (H.isVB hT hv hS').isFiniteQC
  haveI : GlobalTheory.QCoh.IsFiniteQC (toMod (⟨J, T, u⟩ : LB C)) := (isVB_toMod hL).isFiniteQC
  have h3 := hC.deg_shortExact hSE
  unfold degLB
  exact h3
end IsTriangular
end GlobalTheory.TriangularFrames
