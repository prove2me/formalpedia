-- Prove2me | solution 1 for GlobalTheory.HodgeTateCokernel.cokernelBound_of_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:18.210701+00:00
-- url     : https://prove2.me/submissions/958c152d-1a86-4be4-9030-73ce0f51d073

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivGroupTateLieCompat
import Theorems.hex_f2.hex_8d.Thm_GlobalTheory_HodgeTateCokernel_exists_retraction_range
import Theorems.hex_ac.hex_a4.Thm_GlobalTheory_HodgeTateCokernel_dual_ext
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_0c.hex_bf.Thm_GlobalTheory_HTLat_Point_al_tmul
import Theorems.hex_06.hex_80.Thm_GlobalTheory_HTLat_Point_toA_injective
import Theorems.hex_c4.hex_4b.Thm_GlobalTheory_HTLat_isAlt_pairT
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_smul
import Theorems.hex_44.hex_62.Thm_GlobalTheory_PDivGroup_tate_free_perfect
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_WeilIntegral_InOpen_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HodgeTateCokernel
namespace GlobalTheory.HodgeTateCokernel
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), ∀ (G : PDivGroup p O) (e : G.Tate ≃ₗ[ℤ_[p]] P.tateGt) (l : LieG P.Gt ≃ G.Lie) (c : P.T →ₗ[ℤ_[p]] G.dual.Tate) (ζ : (PDivGroup.mu p O).Tate), Function.Bijective (fun a : ℤ_[p] => a • ζ) → (∀ s t, pairing G O s (c t) = pairT P.A P.eps (e s : P.T) t • ζ) → (∀ x t, l x (dlog (G := G) (c t)) = (P.al₀ t).1 x) → Module.Finite O G.omega → Module.Free O G.omega → (∀ w : G.omega, (p : O) ^ 2 • w ∈ Submodule.span O (Set.range (dlog (G := G)))) → CokernelBound P := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ _ Λ _ _ P G e l c ζ hζ hpair hdlog hfin hfree hspan f
  haveI : IsDomain O := P.integers.hom_inj.isDomain (algebraMap O C)
  haveI : IsFractionRing O C := P.integers.isFractionRing
  haveI : IsIntegrallyClosed O := P.integers.isIntegrallyClosed
  have hflip : Function.Bijective (pairT P.A P.eps).flip := by
    have h : (pairT P.A P.eps).flip = -pairT P.A P.eps :=
      LinearMap.ext₂ fun s t => ((isAlt_pairT P.A P.eps).neg_eq s t).symm
    rw [h]
    exact neg_bijective.comp P.pairT_bijective
  obtain ⟨r, hr⟩ : ∃ r : P.T →ₗ[ℤ_[p]] P.tateGt, ∀ s : P.tateGt, r s = s := by
    have h : Module.Finite ℤ_[p] P.T := inferInstance
    unfold Point.tateGt
    exact @exists_retraction_range p _ _ _ (_) (_) _ P.toA_injective h
  let u : ℤ_[p] ≃ₗ[ℤ_[p]] (PDivGroup.mu p O).Tate :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[p] _ ζ) hζ
  have hc : Function.Surjective c := fun χ => by
    obtain ⟨t, ht⟩ := hflip.2
      (u.symm.toLinearMap ∘ₗ (pairing G O).flip χ ∘ₗ e.symm.toLinearMap ∘ₗ r)
    refine ⟨t, (PDivGroup.tate_free_perfect p O C G).2.2.2.2.2.2.2.1 (LinearMap.ext fun s => ?_)⟩
    have h1 : pairT P.A P.eps (e s : P.T) t = u.symm (pairing G O (e.symm (r (e s : P.T))) χ) :=
      LinearMap.congr_fun ht (e s : P.T)
    rw [hr, LinearEquiv.symm_apply_apply] at h1
    change pairing G O s (c t) = pairing G O s χ
    rw [hpair, h1]
    exact u.apply_symm_apply _
  have hp : (p : O) ^ 2 ≠ 0 := pow_ne_zero _ fun h => by
    have h1 := congrArg (algebraMap O C) h
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1
  have hext : ∀ {y z : G.Lie}, (∀ t, y (dlog (G := G) (c t)) = z (dlog (G := G) (c t))) → y = z :=
    fun h => dual_ext hp hspan (by
      rintro _ ⟨χ, rfl⟩
      obtain ⟨t, rfl⟩ := hc χ
      exact h t)
  have hadd : ∀ x y, l (lieAdd x y) = l x + l y := fun x y => hext fun t => by
    rw [LinearMap.add_apply, hdlog, hdlog, hdlog, omega_lieAdd]
  have hsc : ∀ (a : O) x, l (AvDefs.lieScale P.Gt a x) = a • l x := fun a x => hext fun t => by
    rw [LinearMap.smul_apply, hdlog, hdlog, omega_lieScale, smul_eq_mul]
  let F : Module.Dual O (Module.Dual O G.omega) :=
    { toFun := fun y => f.1 (l.symm y)
      map_add' := fun y z => by
        rw [← omega_lieAdd, l.symm_apply_eq.2 ((hadd (l.symm y) (l.symm z)).trans
          (by rw [l.apply_symm_apply, l.apply_symm_apply])).symm]
      map_smul' := fun a y => by
        rw [RingHom.id_apply, smul_eq_mul, ← omega_lieScale,
          l.symm_apply_eq.2 ((hsc a (l.symm y)).trans (by rw [l.apply_symm_apply])).symm] }
  obtain ⟨w, hw⟩ := (Module.bijective_dual_eval O G.omega).2 F
  have hfw : ∀ x, l x w = f.1 x := fun x => by
    have h1 : l x w = f.1 (l.symm (l x)) := LinearMap.congr_fun hw (l x)
    rwa [l.symm_apply_apply] at h1
  have key : ∀ m ∈ Submodule.span O (Set.range (dlog (G := G))),
      ∃ g ∈ LinearMap.range P.al, ∀ x, l x m = g.1 x := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨χ, rfl⟩ := hm
      obtain ⟨t, rfl⟩ := hc χ
      exact ⟨P.al₀ t, ⟨1 ⊗ₜ t, by rw [Point.al_tmul, one_smul]⟩, fun x => hdlog x t⟩
    | zero => exact ⟨0, zero_mem _, fun x => map_zero _⟩
    | add m n _ _ hm hn =>
      obtain ⟨g, hg, h⟩ := hm
      obtain ⟨g', hg', h'⟩ := hn
      exact ⟨g + g', add_mem hg hg', fun x => by rw [map_add, h, h']; rfl⟩
    | smul a m _ hm =>
      obtain ⟨g, hg, h⟩ := hm
      exact ⟨a • g, Submodule.smul_mem _ a hg, fun x => by rw [map_smul, h]; rfl⟩
  obtain ⟨g, hg, h⟩ := key _ (hspan w)
  have h2 : (p : O) ^ 2 • f = g := Subtype.ext (funext fun x => by
    rw [← h, map_smul, hfw]; rfl)
  rw [h2]
  exact hg
end GlobalTheory.HodgeTateCokernel
