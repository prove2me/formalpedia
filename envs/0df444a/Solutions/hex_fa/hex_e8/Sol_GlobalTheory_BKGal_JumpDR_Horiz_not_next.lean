-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.not_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:34:10.713759+00:00
-- url     : https://prove2.me/submissions/946f5037-accf-4091-ac8d-4c5ab167b661

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_67.hex_f1.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_denom
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_eq_cterm_add
import Theorems.hex_ca.hex_47.Thm_GlobalTheory_BKGal_JumpDR_Horiz_hat_mulVec
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_BKGal_JumpDR_Horiz_Ezpow_mul_mem
import Theorems.hex_c2.hex_50.Thm_GlobalTheory_BKGal_JumpDR_Horiz_mem_invE_of_mem_ext
import Theorems.hex_4d.hex_d7.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiVec_mem_Lk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_76.Thm_GlobalTheory_BKGal_JumpDR_Horiz_hatTot_eq_hsum
import Theorems.hex_02.hex_04.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiExt_symm_mem
import Theorems.hex_64.hex_35.Thm_GlobalTheory_BK_E_pow_mul_Ezpow_neg
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_BK_PhiMod_mx_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_8b.hex_1b.Thm_GlobalTheory_BK_exists_eq_algebraMap_add_pow_mul
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_BK_hat_E_pow_mul
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_32.hex_ec.Thm_GlobalTheory_BK_hat_sub
import Theorems.hex_78.hex_0a.Thm_GlobalTheory_BK_invE_A_le_RpiE
import Theorems.hex_70.hex_cf.Thm_GlobalTheory_BK_invE_le_RpiE
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution [NeZero a] (P : PhiMod O K l e a ι) (i : ℤ) {y : Vec K a ι}
    (hy : y ∈ P.ext (invL l (A O K))) (h : InEhat O K l e (i + 1) (constPart P y)) :
    y ∈ P.filL (i + 1) := by
  obtain ⟨N, hN, h⟩ := h
  set p := (i + 1 + N).toNat
  set φ := algebraMap (Ahat O K l e) (AhatE O K l e)
  choose x hx using h
  choose r hr using fun k τ => exists_eq_cterm_add (coordHat P y k τ)
  choose m hm hv using fun k τ => P.mem_extc.1 (mem_tot.1 (xiVec_mem_Lk P k) τ)
  have hX (τ i j) : P.mx τ i j ∈ RpiE O K l e := invE_A_le_RpiE l e (P.mx_mem τ i j)
  obtain ⟨α, hα⟩ := exists_denom (fun q : ZMod a × ι × ι => hat O l e (P.mx q.1 q.2.1 q.2.2))
  choose μ hμ using hα
  choose ρ s hρ using fun τ j => exists_eq_algebraMap_add_pow_mul (EIn l e (invL l (A O K))) (α + p)
    (∑ k, r k τ * toHat O K l e ⟨m k τ j, hm k τ j⟩)
  set z : Vec K a ι := fun τ => P.mx τ *ᵥ fun j => (ρ τ j : K⟦X⟧)
  have hz : z ∈ P.ext (invL l (A O K)) :=
    mem_tot.2 fun τ => P.mem_extc.2 ⟨_, fun j => (ρ τ j).2, rfl⟩
  have hEz : E K l e • z ∈ P.ext (invL l (A O K)) := Submodule.smul_mem _ (EIn l e (invL l (A O K))) hz
  have hyz : y - E K l e • z ∈ P.ext (invL l (A O K)) := sub_mem hy hEz
  rw [← sub_add_cancel y (E K l e • z)]
  refine add_mem (Submodule.mem_sup_left ⟨hyz, ?_⟩) (Submodule.mem_sup_right ?_)
  swap
  · rw [mem_shiftE, smul_smul, mul_comm]
    have := E_pow_mul_Ezpow_neg (K := K) l e 1
    rw [pow_one, Nat.cast_one] at this
    rwa [this, one_smul]
  refine mem_tot.2 fun τ j => Ezpow_mul_mem hN (mem_invE_of_mem_ext P hyz τ j)
    (x := x τ j + Ehat O K l e ^ (N + 1) * ∑ j', μ (τ, j, j') * s τ j') ?_
  have hR {v : Vec K a ι} (hv : v ∈ P.ext (invL l (A O K))) : v τ j ∈ RpiE O K l e :=
    invE_le_RpiE l e (invL_A_le_Rpi l e) (mem_invE_of_mem_ext P hv τ j)
  have h1 : hat O l e ((y - E K l e • z) τ j) =
      P.hatTot y τ j - φ (Ehat O K l e) * hat O l e (z τ j) := by
    have := hat_E_pow_mul (O := O) l e 1 (hR hz)
    rw [pow_one, pow_one] at this
    rw [← this]
    exact hat_sub l e (hR hy) (hR hEz)
  have h2 : hat O l e (z τ j) = ∑ j', hat O l e (P.mx τ j j') * φ (ofAl O K l e (ρ τ j')) := by
    rw [hat_mulVec (hX τ) (fun j => invL_A_le_Rpi l e (ρ τ j).2)]
    exact Finset.sum_congr rfl fun j' _ => by rw [toHat_eq_ofAl l e (g := ρ τ j') rfl]
  have h3 : P.hatTot y τ j = constPart P y τ j + φ (Ehat O K l e) *
      ∑ j', hat O l e (P.mx τ j j') * φ (∑ k, r k τ * toHat O K l e ⟨m k τ j', hm k τ j'⟩) := by
    rw [hatTot_eq_hsum P (xiExt_symm_mem P hy), constPart, hsum, hsum]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : P.hatTot (xiVec P k) τ j =
        ∑ j', hat O l e (P.mx τ j j') * φ (toHat O K l e ⟨m k τ j', hm k τ j'⟩) := by
      rw [← hat_mulVec (hX τ) (hm k τ), ← hv]
      rfl
    conv_lhs => rw [hr k τ, map_add, add_mul]
    congr 1
    rw [h4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul, map_mul]
    ring
  have h5 : ∑ j', hat O l e (P.mx τ j j') * φ (∑ k, r k τ * toHat O K l e ⟨m k τ j', hm k τ j'⟩) =
      hat O l e (z τ j) + φ (Ehat O K l e) ^ p * φ (∑ j', μ (τ, j, j') * s τ j') := by
    rw [h2, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have h6 : φ (μ (τ, j, j')) = φ (Ehat O K l e) ^ α * hat O l e (P.mx τ j j') :=
      (hμ (τ, j, j')).trans (by rw [map_pow])
    have h7 : ∑ k, r k τ * toHat O K l e ⟨m k τ j', hm k τ j'⟩ =
      ofAl O K l e (ρ τ j') + Ehat O K l e ^ (α + p) * s τ j' := hρ τ j'
    rw [h7, map_add, map_mul, map_mul, map_pow, h6]
    ring
  have h8 := hx τ j
  rw [h1, h3, h5, mul_add, map_add, h8]
  simp only [map_mul, map_pow]
  ring
end GlobalTheory.BKGal.JumpDR.Horiz
