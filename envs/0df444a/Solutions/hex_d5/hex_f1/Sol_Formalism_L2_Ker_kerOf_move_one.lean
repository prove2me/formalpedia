-- Prove2me | solution 1 for Formalism.L2.Ker.kerOf_move_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:02.462413+00:00
-- url     : https://prove2.me/submissions/b9b1bbfb-5ea0-44cd-bb4b-c56fda38f9a7

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Theorems.hex_05.hex_14.Thm_Formalism_L2_Ker_conjE_apply
import Theorems.hex_a0.hex_6b.Thm_Formalism_L2_Ker_homAt_gmap
import Theorems.hex_17.hex_ab.Thm_Formalism_L2_Ker_divLat_map
import Theorems.hex_ed.hex_95.Thm_Formalism_L2_Ker_mulLat_map
import Theorems.hex_dc.hex_d7.Thm_Formalism_L2_Ker_latSum_map
import Theorems.hex_5a.hex_60.Thm_Formalism_L2_Ker_finsum_map_of_injective
import Theorems.hex_79.hex_55.Thm_Formalism_L2_Ker_isSdLat_gmap
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {K : Type} [Field K] {a b : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 E))}
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace Formalism.L2.Ker
theorem _root_.solution {th : ThDist E K a b SB V V'} {Sall : Finset (HeightOneSpectrum (𝓞 E))} {D cA cB : ℕ}
    {rho : UF E a →* Module.End K V} {rho' : UF E b →* Module.End K V'} {sS sT : SB → E → K}
    (hth : ThDist.Ok th Sall D rho rho' sS sT)
    {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)} (hN : IsSdLat N) (hN' : IsSdLat N')
    (fr : Frs E a SB) (fr' : Frs E b SB) (γ : UF E a) (γ' : UF E b)
    (Ξ Ξ₁ : HomE E a b → K) (c : K)
    (hinv : ∀ x z, z ∈ mulLat cB (homAt Sall N N') → Ξ (x + z) = Ξ x)
    (hΞ : ∀ x, Ξ₁ (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = c * Ξ x) :
    kerOf th Sall cA cB (gmap γ.1 N) (fun P => γ.1 * fr P) (gmap γ'.1 N') (fun P => γ'.1 * fr' P) Ξ₁ =
      c • ((rho' γ') ∘ₗ kerOf th Sall cA cB N fr N' fr' Ξ ∘ₗ (rho γ⁻¹)) := by
  have hsd := isSdLat_gmap hN γ
  have hsd' := isSdLat_gmap hN' γ'
  have hH := homAt_gmap Sall γ.1 γ'.1 N N'
  have hΞ' : ∀ y, Ξ₁ y = c * Ξ ((conjE γ.1 γ'.1).symm y) := fun y => by
    have := hΞ ((conjE γ.1 γ'.1).symm y)
    rwa [← conjE_apply, LinearEquiv.apply_symm_apply] at this
  have step : (fun x => Ξ₁ x • th (gmap γ.1 N) (fun P => γ.1 * fr P) (gmap γ'.1 N') (fun P => γ'.1 * fr' P) cB x) =
      fun x => (c * Ξ ((conjE γ.1 γ'.1).symm x)) • th (gmap γ.1 N) (fun P => γ.1 * fr P) (gmap γ'.1 N') (fun P => γ'.1 * fr' P) cB x := by
    funext x
    rw [hΞ']
  unfold kerOf
  rw [step, hH, divLat_map, mulLat_map, latSum_map]
  · unfold latSum
    simp only [LinearEquiv.symm_apply_apply]
    simp only [conjE_apply]
    simp only [hth.equiv γ γ' N fr N' fr' cB _ hN hN']
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · let T : (V →ₗ[K] V') →+ (V →ₗ[K] V') :=
        { toFun := fun f => c • (rho' γ' ∘ₗ f ∘ₗ rho γ⁻¹)
          map_zero' := by simp
          map_add' := fun f g => by simp [LinearMap.add_comp, LinearMap.comp_add, smul_add] }
      have e1 : ∀ w, rho γ⁻¹ (rho γ w) = w := fun w => by
        show (rho γ⁻¹ * rho γ) w = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      have e2 : ∀ w, rho' γ'⁻¹ (rho' γ' w) = w := fun w => by
        show (rho' γ'⁻¹ * rho' γ') w = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      have hT : Function.Injective T := by
        intro f g h
        have h1 := congrArg (fun u => c⁻¹ • u) h
        simp only [T, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inv_smul_smul₀ hc] at h1
        refine LinearMap.ext fun v => ?_
        have h2 := LinearMap.congr_fun h1 (rho γ v)
        simp only [LinearMap.comp_apply, e1] at h2
        have h3 := congrArg (rho' γ'⁻¹) h2
        rwa [e2, e2] at h3
      have hTa : ∀ f, T f = c • (rho' γ' ∘ₗ f ∘ₗ rho γ⁻¹) := fun _ => rfl
      rw [← hTa, ← finsum_map_of_injective T hT]
      apply finsum_congr
      intro z
      rw [hTa]
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  · intro x z hz
    have hz' : (conjE γ.1 γ'.1).symm z ∈ mulLat cB (homAt Sall N N') := (Submodule.mem_map_equiv _).1 hz
    rw [map_add, hinv _ _ hz', hth.cong _ _ _ _ cB (x + z) x hsd hsd' (by rw [hH, mulLat_map, add_sub_cancel_left]; exact hz)]
end Formalism.L2.Ker
