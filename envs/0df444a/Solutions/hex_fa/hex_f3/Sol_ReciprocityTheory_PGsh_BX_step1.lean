-- Prove2me | solution 1 for ReciprocityTheory.PGsh.BX.step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:34:57.656704+00:00
-- url     : https://prove2.me/submissions/d322028d-843f-45c2-9013-6bfaa5cc8f9b

import Definitions.hex_7f.hex_21.Def_ReciprocityTheory_DualLattices_NsmulTensorEqZero
import Definitions.hex_ab.hex_a5.Def_ReciprocityTheory_DualLattices_SmKerSurj
import Definitions.hex_4f.hex_5b.Def_ReciprocityTheory_DualLattices_TangentPairingStatement
import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_DualLattices_TotalFibreMapTotalFibreNsmulSnd
import Theorems.hex_43.hex_eb.Thm_ReciprocityTheory_PGsh_BX_tot_ext
import Theorems.hex_7e.hex_8d.Thm_ReciprocityTheory_PGsh_BX_tot_eq
import Theorems.hex_95.hex_cf.Thm_ReciprocityTheory_PGsh_BX_Tmap_comp
import Theorems.hex_87.hex_1c.Thm_ReciprocityTheory_PGsh_BX_Tmap_Tsw
import Theorems.hex_cd.hex_51.Thm_ReciprocityTheory_PGsh_BX_totalFibreMap_totalFibreNsmulSnd
import Theorems.hex_63.hex_33.Thm_ReciprocityTheory_PGsh_BX_Tmap_Tsmul
import Theorems.hex_60.hex_31.Thm_ReciprocityTheory_PGsh_BX_fibreG_unique
import Theorems.hex_95.hex_39.Thm_ReciprocityTheory_PGsh_BX_exists_lift_of_isFibreSq
import Theorems.hex_56.hex_46.Thm_ReciprocityTheory_PGsh_BX_ext_of_isFibreSq
import Theorems.hex_11.hex_0e.Thm_P2M_RH_P2M_ReciprocityTheory_PGsh_DualPair___comp___27dea36124af_608b5bca99eb579b
import Theorems.hex_fe.hex_6d.Thm_P2M_RH_P2M_ReciprocityTheory_PGsh_LHom_ext__04d8c2f369fc_bb2327b66623d504
import Theorems.hex_3b.hex_15.Thm_P2M_ReciprocityTheory_PGsh___comp_sm_0df11068a3ae
import Theorems.hex_fc.hex_ec.Thm_P2M_ReciprocityTheory_PGsh_p__comp____99b01a1e79c6
import Theorems.hex_46.hex_4c.Thm_P2M_ReciprocityTheory_PGsh_p__comp____fafa32ea7a88
import Theorems.hex_73.hex_34.Thm_P2M_ReciprocityTheory_PGsh_p__ker_f3a3b4e4fa59
import Theorems.hex_30.hex_50.Thm_P2M_ReciprocityTheory_PGsh_p__sqZero_400d97111e57
import Theorems.hex_33.hex_19.Thm_P2M_ReciprocityTheory_PGsh_sm_comp____a42742269e01
import Theorems.hex_64.hex_67.Thm_ReciprocityTheory_PGsh_BX_exists_cast
import Theorems.hex_91.hex_b6.Thm_ReciprocityTheory_PGsh_BX_exists_lift_red
import Theorems.hex_11.hex_2c.Thm_ReciprocityTheory_PGsh_BX_ht_gen
import Theorems.hex_2e.hex_4c.Thm_ReciprocityTheory_PGsh_BX_nsmul2_hcongr
import Theorems.hex_00.hex_12.Thm_ReciprocityTheory_PGsh_BX_nsmul2_smul
import Theorems.hex_f0.hex_71.Thm_ReciprocityTheory_PGsh_BX_pmap_congr_hom
import Theorems.hex_f5.hex_a3.Thm_ReciprocityTheory_PGsh_BX_pmap_hcongr
import Theorems.hex_1f.hex_1a.Thm_ReciprocityTheory_PGsh_BX_smul_hcongr
import Theorems.hex_8d.hex_a4.Thm_ReciprocityTheory_PGsh_BX_sw_hcongr
import Theorems.hex_e4.hex_bf.Thm_ReciprocityTheory_PGsh_BX_sw_zero1
import Theorems.hex_2e.hex_89.Thm_ReciprocityTheory_PGsh_BX_sw_zero2
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_e8.hex_04.Thm_ReciprocityTheory_PGsh_FP_isFibreSq
import Theorems.hex_cf.hex_61.Thm_ReciprocityTheory_PGsh_LHom_mul_eq_zero
import Theorems.hex_a7.hex_b0.Thm_ReciprocityTheory_PGsh_LHom_nilSurj_of_sqZero
import Theorems.hex_5a.hex_70.Thm_ReciprocityTheory_PGsh_LHom_pow_eq_one
import Theorems.hex_81.hex_16.Thm_ReciprocityTheory_PGsh_LHom_sqZero_of_span
import Theorems.hex_00.hex_07.Thm_ReciprocityTheory_PGsh_evalT_mem
import Theorems.hex_e5.hex_c6.Thm_ReciprocityTheory_PGsh_evalT_nat
import Theorems.hex_ad.hex_48.Thm_ReciprocityTheory_PGsh_sm_ker_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.BX
variable (B : BX R₀)
namespace ReciprocityTheory.PGsh.BX
theorem _root_.solution {R' R : LAlg R₀} (π : LHom R' R) (Dp : DualPair R) (ξ : (R' : Type u))
    (hsurj : Function.Surjective π.1) (hker : RingHom.ker π.1 = Ideal.span {ξ}) (hsq : ξ * ξ = 0)
    (hB2 : HighestWeightVectorUniformBounds B) (N : ℕ) (hN : (N : (R' : Type u)) = 0) :
    ∃ O : ∀ V W : B.gg ⊗[R₀] π.ker, B.P R' (B.tg π (π.sqZero_of_span ξ hsurj hker hsq) V)
        (B.tg π (π.sqZero_of_span ξ hsurj hker hsq) W),
      (∀ V W, B.sw (O V W) = O W V) ∧
      ∀ (V W : B.gg ⊗[R₀] π.ker) (th : B.G R') (h : B.gg →ₗ[R₀] (R' : Type u))
        (hW : N • th = B.tg π (π.sqZero_of_span ξ hsurj hker hsq) W),
        B.IsHeight Dp N (B.map π th) (π.1.toLinearMap ∘ₗ h) →
        ∀ u : B.P R' (B.tg π (π.sqZero_of_span ξ hsurj hker hsq) V) th,
        HEq (B.pmap π u) (B.zero1 (B.map π th)) →
        ∃ c : (R' : Type u)ˣ, (c : (R' : Type u)) = 1 - B.evK π h V ∧
          B.tr2 hW (B.nsmul2 u N) = B.smul c (O V W) := by
  have hπ : π.SqZero := π.sqZero_of_span ξ hsurj hker hsq
  have hNR : (N : (R : Type u)) = 0 := by rw [← map_natCast π.1, hN, map_zero]
  have hfs : IsFibreSq (FP.p₁ π Dp.π) (FP.p₂ π Dp.π) π Dp.π :=
    FP.isFibreSq π Dp.π (LHom.nilSurj_of_sqZero hπ) (LHom.nilSurj_of_sqZero Dp.sqZero)
  have hp₁ : (FP.p₁ π Dp.π).SqZero := p₁_sqZero π Dp
  have hfs2 : IsFibreSq (FP.p₁ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π))
      (FP.p₂ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π)) (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) :=
    FP.isFibreSq _ _ (LHom.nilSurj_of_sqZero hp₁) (LHom.nilSurj_of_sqZero hp₁)
  have hsι := sm_comp_ι₁ π Dp hsurj hker hsq
  have hp₁ι := p₁_comp_ι₁ π Dp
  have hp₂ι := p₂_comp_ι₁ π Dp
  have hπs := π_comp_sm π Dp ξ hsurj hker hsq
  have hσ : ∀ y, B.map Dp.π (B.map Dp.σ y) = y := fun y => by
    rw [← B.map_comp, Dp.π_comp_σ, B.map_id]
  have htg0 : ∀ V, B.map π (B.tg π hπ V) = 0 := fun V => (B.tg_ker π hπ _).2 ⟨V, rfl⟩
  have htgD0 : ∀ Y, B.map Dp.π (B.tg Dp.π Dp.sqZero Y) = 0 :=
    fun Y => (B.tg_ker Dp.π Dp.sqZero _).2 ⟨Y, rfl⟩
  have htgp0 : ∀ Y, B.map (FP.p₁ π Dp.π) (B.tg (FP.p₁ π Dp.π) hp₁ Y) = 0 :=
    fun Y => (B.tg_ker (FP.p₁ π Dp.π) hp₁ _).2 ⟨Y, rfl⟩
  choose pre hpre using fun V =>
    LinearMap.lTensor_surjective B.gg (sm_ker_surj π Dp hsurj hker hsq) V
  have hx2 : ∀ V, B.map (FP.p₂ π Dp.π) (B.tg (FP.p₁ π Dp.π) hp₁ (pre V)) =
      B.tg Dp.π Dp.sqZero (LinearMap.lTensor B.gg
        ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V)) :=
    fun V => (B.tg_nat _ Dp.π hp₁ Dp.sqZero (FP.p₂ π Dp.π) (p₂_ker π Dp) (pre V)).symm
  have hx3 : ∀ V, B.map (sm π Dp ξ hsurj hker hsq) (B.tg (FP.p₁ π Dp.π) hp₁ (pre V)) =
      B.tg π hπ V := fun V => by
    rw [← B.tg_nat _ π hp₁ hπ (sm π Dp ξ hsurj hker hsq) (sm_ker π Dp hsurj hker hsq), hpre]
  have hy1 : ∀ W, B.map (FP.p₁ π Dp.π) (B.map (ι₁ π Dp) (B.tg π hπ W)) = B.tg π hπ W :=
    fun W => by rw [← B.map_comp, hp₁ι, B.map_id]
  have hy2 : ∀ W, B.map (FP.p₂ π Dp.π) (B.map (ι₁ π Dp) (B.tg π hπ W)) = 0 :=
    fun W => by rw [← B.map_comp, hp₂ι, B.map_comp, htg0, map_zero]
  have hy3 : ∀ W, B.map (sm π Dp ξ hsurj hker hsq) (B.map (ι₁ π Dp) (B.tg π hπ W)) =
      B.tg π hπ W := fun W => by rw [← B.map_comp, hsι, B.map_id]

  have hcompat : ∀ V W, B.Tmap π (⟨0, B.tg π hπ W, B.zero1 (B.tg π hπ W)⟩ : B.Tot R') =
      B.Tmap Dp.π ⟨B.tg Dp.π Dp.sqZero (LinearMap.lTensor B.gg
        ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V)), 0,
        B.zero2 (B.tg Dp.π Dp.sqZero (LinearMap.lTensor B.gg
        ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V)))⟩ := fun V W =>
    B.tot_ext (by show B.map π 0 = B.map Dp.π _; rw [map_zero, htgD0])
      (by show B.map π _ = B.map Dp.π 0; rw [map_zero, htg0])
      (by
        show HEq (B.pmap π (B.zero1 _)) (B.pmap Dp.π (B.zero2 _))
        refine (B.zeroFst_nat π _).trans ?_
        refine (B.heq_zero1 (htg0 W)).trans ?_
        rw [B.zeroFst_zero]
        exact (B.heq_zero2 (htgD0 _).symm).trans (B.zeroSnd_nat Dp.π _).symm)
  choose oD hoD using fun V W => B.exists_lift_of_isFibreSq hfs _ _ (hcompat V W)
  have hoD1 : ∀ V W, (oD V W).1 = B.tg (FP.p₁ π Dp.π) hp₁ (pre V) := fun V W =>
    B.fibreG_unique hfs (((B.tot_eq (hoD V W).1).1).trans (htgp0 _).symm)
      (((B.tot_eq (hoD V W).2).1).trans (hx2 V).symm)
  have hoD2 : ∀ V W, (oD V W).2.1 = B.map (ι₁ π Dp) (B.tg π hπ W) := fun V W =>
    B.fibreG_unique hfs (((B.tot_eq (hoD V W).1).2.1).trans (hy1 W).symm)
      (((B.tot_eq (hoD V W).2).2.1).trans (hy2 W).symm)
  have hOi1 : ∀ V W, B.map (sm π Dp ξ hsurj hker hsq) (oD V W).1 = B.tg π hπ V :=
    fun V W => by rw [hoD1, hx3]
  have hOi2 : ∀ V W, B.map (sm π Dp ξ hsurj hker hsq) (oD V W).2.1 = B.tg π hπ W :=
    fun V W => by rw [hoD2, hy3]
  choose O hO using fun V W =>
    B.exists_cast (hOi1 V W) (hOi2 V W) (B.pmap (sm π Dp ξ hsurj hker hsq) (oD V W).2.2)
  refine ⟨O, ?_, ?_⟩
  ·
    intro V W
    have hc2 : B.Tmap (FP.p₁ π Dp.π) (⟨B.tg (FP.p₁ π Dp.π) hp₁ (pre W), 0,
        B.zero2 (B.tg (FP.p₁ π Dp.π) hp₁ (pre W))⟩ : B.Tot (FP π Dp.π)) =
        B.Tmap (FP.p₁ π Dp.π) ⟨0, B.tg (FP.p₁ π Dp.π) hp₁ (pre V),
          B.zero1 (B.tg (FP.p₁ π Dp.π) hp₁ (pre V))⟩ :=
      B.tot_ext (by show B.map _ _ = B.map _ 0; rw [htgp0, map_zero])
        (by show B.map _ 0 = B.map _ _; rw [htgp0, map_zero])
        (by
          show HEq (B.pmap _ (B.zero2 _)) (B.pmap _ (B.zero1 _))
          refine (B.zeroSnd_nat _ _).trans ?_
          refine (B.heq_zero2 (htgp0 _)).trans ?_
          rw [← B.zeroFst_zero]
          exact (B.heq_zero1 (htgp0 _).symm).trans (B.zeroFst_nat _ _).symm)
    obtain ⟨o2, ho2a, ho2b⟩ := B.exists_lift_of_isFibreSq hfs2 _ _ hc2
    have hφ : ∀ t : (FP (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) : Type u),
        π.1 (((sm π Dp ξ hsurj hker hsq).comp (FP.p₂ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π))).1 t) =
        Dp.π.1 (((FP.p₂ π Dp.π).comp (FP.p₁ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π))).1 t) := fun t => by
      have e1 := congrArg (fun φ : LHom (FP π Dp.π) R => φ.1 t.1.2) hπs
      have e2 : t.1.1.1.1 = t.1.2.1.1 := FP.mem (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) t
      show π.1 ((sm π Dp ξ hsurj hker hsq).1 t.1.2) = Dp.π.1 t.1.1.1.2
      refine e1.trans ?_
      show π.1 t.1.2.1.1 = _
      rw [← e2]; exact FP.mem π Dp.π t.1.1
    have hψ : ∀ t : (FP (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) : Type u),
        π.1 (((sm π Dp ξ hsurj hker hsq).comp (FP.p₁ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π))).1 t) =
        Dp.π.1 (((FP.p₂ π Dp.π).comp (FP.p₂ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π))).1 t) := fun t => by
      have e1 := congrArg (fun φ : LHom (FP π Dp.π) R => φ.1 t.1.1) hπs
      have e2 : t.1.1.1.1 = t.1.2.1.1 := FP.mem (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) t
      show π.1 ((sm π Dp ξ hsurj hker hsq).1 t.1.1) = Dp.π.1 t.1.2.1.2
      refine e1.trans ?_
      show π.1 t.1.1.1.1 = _
      rw [e2]; exact FP.mem π Dp.π t.1.2
    let φ := FP.lift π Dp.π _ _ hφ
    let ψ := FP.lift π Dp.π _ _ hψ
    have hsφψ : (sm π Dp ξ hsurj hker hsq).comp φ = (sm π Dp ξ hsurj hker hsq).comp ψ :=
      LHom.ext' fun t => by
        show (t.1.2.1.1 + ell π ξ hsurj (Dp.κ t.1.2.1.2)) + ell π ξ hsurj (Dp.κ t.1.1.1.2) =
          (t.1.1.1.1 + ell π ξ hsurj (Dp.κ t.1.1.1.2)) + ell π ξ hsurj (Dp.κ t.1.2.1.2)
        rw [show t.1.1.1.1 = t.1.2.1.1 from FP.mem (FP.p₁ π Dp.π) (FP.p₁ π Dp.π) t]; ring
    have hφo : B.Tmap φ o2 = oD W V := B.ext_of_isFibreSq hfs
      (by
        rw [← B.Tmap_comp, (hoD W V).1,
          show (FP.p₁ π Dp.π).comp φ = (sm π Dp ξ hsurj hker hsq).comp
            (FP.p₂ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π)) from LHom.ext' fun _ => rfl,
          B.Tmap_comp, ho2b]
        exact B.tot_ext (map_zero _) (hx3 V) ((B.zeroFst_nat _ _).trans (B.heq_zero1 (hx3 V))))
      (by
        rw [← B.Tmap_comp, (hoD W V).2,
          show (FP.p₂ π Dp.π).comp φ = (FP.p₂ π Dp.π).comp
            (FP.p₁ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π)) from LHom.ext' fun _ => rfl,
          B.Tmap_comp, ho2a]
        exact B.tot_ext (hx2 W) (map_zero _) ((B.zeroSnd_nat _ _).trans (B.heq_zero2 (hx2 W))))
    have hψo : B.Tmap ψ o2 = B.Tsw (oD V W) := B.ext_of_isFibreSq hfs
      (by
        rw [← B.Tmap_comp, B.Tmap_Tsw, (hoD V W).1,
          show (FP.p₁ π Dp.π).comp ψ = (sm π Dp ξ hsurj hker hsq).comp
            (FP.p₁ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π)) from LHom.ext' fun _ => rfl,
          B.Tmap_comp, ho2a]
        exact B.tot_ext (hx3 W) (map_zero _) ((B.zeroSnd_nat _ _).trans
          ((B.heq_zero2 (hx3 W)).trans (heq_of_eq (B.sw_zero1 _).symm))))
      (by
        rw [← B.Tmap_comp, B.Tmap_Tsw, (hoD V W).2,
          show (FP.p₂ π Dp.π).comp ψ = (FP.p₂ π Dp.π).comp
            (FP.p₂ (FP.p₁ π Dp.π) (FP.p₁ π Dp.π)) from LHom.ext' fun _ => rfl,
          B.Tmap_comp, ho2b]
        exact B.tot_ext (map_zero _) (hx2 V) ((B.zeroFst_nat _ _).trans
          ((B.heq_zero1 (hx2 V)).trans (heq_of_eq (B.sw_zero2 _).symm))))
    have key : B.Tmap (sm π Dp ξ hsurj hker hsq) (oD W V) =
        B.Tsw (B.Tmap (sm π Dp ξ hsurj hker hsq) (oD V W)) := by
      rw [← hφo, ← B.Tmap_comp, hsφψ, B.Tmap_comp, hψo, B.Tmap_Tsw]
    obtain ⟨-, -, k3⟩ := B.tot_eq key
    apply eq_of_heq
    refine (B.sw_hcongr (hOi1 V W).symm (hOi2 V W).symm (hO V W)).trans ?_
    exact k3.symm.trans (hO W V).symm
  ·
    intro V W th h hW hh u hu
    obtain ⟨-, ⟨-, hNX, -⟩, -⟩ := hh 0
    obtain ⟨u₀, hu₀⟩ := B.exists_lift_red Dp (htgD0 (LinearMap.lTensor B.gg
        ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V))) (hσ (B.map π th))
      (B.zero1 (B.map π th))
    obtain ⟨-, cD, hcD, hN2⟩ :=
      B.ht_gen Dp hB2 N hNR (B.map π th) (π.1.toLinearMap ∘ₗ h) hh _ u₀ hu₀
    have hc3 : B.Tmap π (⟨0, th, B.zero1 th⟩ : B.Tot R') =
        B.Tmap Dp.π ⟨B.tg Dp.π Dp.sqZero (LinearMap.lTensor B.gg
          ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V)),
          B.map Dp.σ (B.map π th), u₀⟩ :=
      B.tot_ext (by show B.map π 0 = B.map Dp.π _; rw [map_zero, htgD0])
        (hσ (B.map π th)).symm ((B.zeroFst_nat π th).trans hu₀.symm)
    obtain ⟨uD, huDa, huDb⟩ := B.exists_lift_of_isFibreSq hfs _ _ hc3
    have huD1 : uD.1 = B.tg (FP.p₁ π Dp.π) hp₁ (pre V) := B.fibreG_unique hfs
      (((B.tot_eq huDa).1).trans (htgp0 _).symm) (((B.tot_eq huDb).1).trans (hx2 V).symm)
    have huD2 : uD.2.1 = B.map (ι₁ π Dp) th := B.fibreG_unique hfs
      (((B.tot_eq huDa).2.1).trans (by rw [← B.map_comp (ι₁ π Dp) (FP.p₁ π Dp.π), hp₁ι, B.map_id]))
      (((B.tot_eq huDb).2.1).trans (by rw [← B.map_comp (ι₁ π Dp) (FP.p₂ π Dp.π), hp₂ι, B.map_comp]))
    have hi1 : B.map (sm π Dp ξ hsurj hker hsq) uD.1 = B.tg π hπ V := by rw [huD1, hx3]
    have hi2 : B.map (sm π Dp ξ hsurj hker hsq) uD.2.1 = th := by
      rw [huD2, ← B.map_comp, hsι, B.map_id]
    obtain ⟨w', hw'⟩ := B.exists_cast hi1 hi2 (B.pmap (sm π Dp ξ hsurj hker hsq) uD.2.2)
    have hw'red : HEq (B.pmap π w') (B.zero1 (B.map π th)) := by
      refine (B.pmap_hcongr π hi1.symm hi2.symm hw').trans ?_
      refine (B.pmap_comp _ π _).symm.trans ?_
      refine (B.pmap_congr_hom hπs _).trans ?_
      refine (B.pmap_comp _ π _).trans ?_
      obtain ⟨e1, e2, e3⟩ := B.tot_eq huDa
      refine (B.pmap_hcongr π e1 e2 e3).trans ?_
      exact B.zeroFst_nat π th
    obtain ⟨μ, rfl⟩ := B.exists_smul w' u
    have hμ : Units.map (π.1 : (R' : Type u) →* (R : Type u)) μ = 1 := by
      apply B.smul_eq_self (u := B.pmap π w')
      rw [← B.pmap_smul]
      exact eq_of_heq (hu.trans hw'red.symm)
    have hμN : μ ^ N = 1 :=
      LHom.pow_eq_one hπ hN μ (by have := congrArg Units.val hμ; simpa using this)
    obtain ⟨e, hedef⟩ : ∃ e, e = evalT ((ι₁ π Dp).1.toLinearMap ∘ₗ h) (FP.p₁ π Dp.π).ker (pre V) :=
      ⟨_, rfl⟩
    have he1 : (FP.p₁ π Dp.π).1 e = 0 := by
      rw [hedef]; exact (RingHom.mem_ker).1 (evalT_mem _ _ _)
    have hee : e * e = 0 := LHom.mul_eq_zero hp₁ he1 he1
    have hl1 : Units.map ((FP.p₁ π Dp.π).1 : (FP π Dp.π : Type u) →* (R' : Type u))
        (unitSub e hee) = 1 := Units.ext (by
      show (FP.p₁ π Dp.π).1 (1 - e) = 1; rw [map_sub, map_one, he1, sub_zero])
    have hp₂e : (FP.p₂ π Dp.π).1 e = evalT (Dp.σ.1.toLinearMap ∘ₗ (π.1.toLinearMap ∘ₗ h))
        Dp.π.ker (LinearMap.lTensor B.gg
          ((FP.p₂ π Dp.π).1.toLinearMap.restrict (p₂_ker π Dp)) (pre V)) := by
      rw [hedef, evalT_nat (FP.p₂ π Dp.π).1 _ _ _ (p₂_ker π Dp)]; rfl
    have hl2 : Units.map ((FP.p₂ π Dp.π).1 : (FP π Dp.π : Type u) →* (Dp.D : Type u))
        (unitSub e hee) = cD := Units.ext (by
      show (FP.p₂ π Dp.π).1 (1 - e) = (cD : (Dp.D : Type u)); rw [map_sub, map_one, hp₂e, hcD])
    have hse : (sm π Dp ξ hsurj hker hsq).1 e = B.evK π h V := by
      rw [hedef, evalT_nat (sm π Dp ξ hsurj hker hsq).1 _ _ _ (sm_ker π Dp hsurj hker hsq), hpre]
      show evalT _ π.ker V = evalT h π.ker V
      congr 1
      ext g
      exact congrArg (fun φ : LHom R' R' => φ.1 (h g)) hsι
    refine ⟨Units.map ((sm π Dp ξ hsurj hker hsq).1 : (FP π Dp.π : Type u) →* (R' : Type u))
      (unitSub e hee), by
      show (sm π Dp ξ hsurj hker hsq).1 (1 - e) = 1 - B.evK π h V; rw [map_sub, map_one, hse], ?_⟩
    have hkey : B.totalFibreNsmulSnd N uD = B.Tsmul (unitSub e hee) (oD V W) := B.ext_of_isFibreSq hfs
      (by
        rw [B.totalFibreMap_totalFibreNsmulSnd, huDa, B.Tmap_Tsmul, hl1, (hoD V W).1]
        exact B.tot_ext rfl hW ((B.nsmul2_zero1 th N).trans
          ((B.heq_zero1 hW).trans (heq_of_eq (B.one_smul _).symm))))
      (by
        rw [B.totalFibreMap_totalFibreNsmulSnd, huDb, B.Tmap_Tsmul, hl2, (hoD V W).2]
        exact B.tot_ext rfl hNX hN2)
    have k := congrArg (B.Tmap (sm π Dp ξ hsurj hker hsq)) hkey
    rw [B.totalFibreMap_totalFibreNsmulSnd, B.Tmap_Tsmul] at k
    obtain ⟨-, -, k3⟩ := B.tot_eq k
    apply eq_of_heq
    refine (B.castSnd_heq hW _).trans ?_
    rw [B.nsmul2_smul, hμN, B.one_smul]
    refine (B.nsmul2_hcongr hi1.symm hi2.symm N hw').trans ?_
    refine k3.trans ?_
    exact B.smul_hcongr (hOi1 V W) (hOi2 V W) _ (hO V W).symm
end ReciprocityTheory.PGsh.BX
