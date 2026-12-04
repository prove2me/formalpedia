-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:31:57.761487+00:00
-- url     : https://prove2.me/submissions/50d26e79-7aaf-4907-8f68-d50214e596b0

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_e1.hex_4f.Thm_GlobalTheory_HWL_FixedBasis_exists_det_ne_zero
import Theorems.hex_d9.hex_cf.Thm_GlobalTheory_HWL_FixedBasis_act_teich
import Theorems.hex_dd.hex_ed.Thm_GlobalTheory_HWL_FixedBasis_act_eps
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_HWL_FixedBasis_pow_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution (hF : FaithH AI) {H : Type} [Group H] (f : H →* GQ l) (hf : ∀ h, P.χQ (f h) = 1)
    (L : FinExt l) (hL : ∀ g ∈ GK L, P.χQ g = 1 → g ∈ f.range) (N : Subgroup H)
    (hN : ∀ h, h ∈ N ↔ f h ∈ GK L) [Fintype (H ⧸ N)] {μ : Type} [Fintype μ] [DecidableEq μ]
    (B : H ⧸ N → Matrix μ μ ℤ_[l]) (q₀ : H ⧸ N) (hB : IsUnit (B q₀).det) :
    ∃ y : WCb l, (∀ ν ∈ N, AI.actWCbHom (f ν) y = y) ∧
      IsUnit (∑ q, AI.actWCbHom (f q.out) y • (B q).map (algebraMap ℤ_[l] (WCb l))).det := by
  let A : Subring (OCb l) :=
    { carrier := {x | ∀ ν ∈ N, AI.actT (f ν) x = x}
      mul_mem' := fun hx hy ν hν => by rw [map_mul, hx ν hν, hy ν hν]
      one_mem' := fun ν _ => map_one _
      add_mem' := fun hx hy ν hν => by rw [map_add, hx ν hν, hy ν hν]
      zero_mem' := fun ν _ => map_zero _
      neg_mem' := fun hx ν hν => by rw [map_neg, hx ν hν] }
  let s : H ⧸ N → A →+* Cb l := fun q =>
    (algebraMap (OCb l) (Cb l)).comp ((AI.actT (f q.out)).toRingHom.comp A.subtype)
  have hs : ∀ q (x : A), s q x = algebraMap (OCb l) (Cb l) (AI.actT (f q.out) x) := fun _ _ => rfl
  have hinj := IsFractionRing.injective (OCb l) (Cb l)
  have hsi : Function.Injective s := fun q q' h => by
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq, hN]
    refine hF L _ (hf _) fun x hx => ?_
    have hxA : x ∈ A := fun ν hν => hx _ ((hN ν).1 hν) (hf ν)
    have h1 : AI.actT (f q.out) x = AI.actT (f q'.out) x :=
      hinj (DFunLike.congr_fun h ⟨x, hxA⟩)
    rw [map_mul, map_mul, RingAut.mul_apply]
    erw [← h1]
    rw [← RingAut.mul_apply, ← map_mul, ← map_mul]
    erw [inv_mul_cancel]
    rw [map_one, map_one]
    rfl
  have hfix : ∀ (n : ℕ) h, AI.actT (f h) ((AI.ε - 1) ^ n) = (AI.ε - 1) ^ n := fun n h => by
    rw [map_pow, map_sub, map_one, act_eps AI _ (hf h)]
  let z : ℤ_[l] →+* Cb l := WittVector.constantCoeff.comp (algebraMap ℤ_[l] (WCb l))
  obtain ⟨y, hy⟩ := exists_det_ne_zero s hsi
    (Set.range fun n : ℕ => algebraMap (OCb l) (Cb l) ((AI.ε - 1) ^ n))
    (Set.infinite_range_of_injective (hinj.comp (pow_injective AI)))
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨(AI.ε - 1) ^ n, fun ν _ => hfix n ν⟩, fun q => by rw [hs, hfix]⟩)
    (fun q => (B q).map z) q₀ (by
      have := (hB.map z).ne_zero
      rwa [RingHom.map_det] at this)
  refine ⟨WittVector.teichmuller l (algebraMap (OCb l) (Cb l) y), fun ν hν => ?_, ?_⟩
  · rw [act_teich, y.2 ν hν]
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, RingHom.map_det]
    refine fun h0 => hy (Eq.trans (congrArg Matrix.det ?_) h0)
    symm
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, act_teich, hs]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rfl
end GlobalTheory.HWL.FixedBasis
