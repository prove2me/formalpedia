-- Prove2me | solution 1 for UpperTheory.V.ZK.sPrismMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:42.380405+00:00
-- url     : https://prove2.me/submissions/c8d10c4a-17b0-412d-bec0-60f09e65e537

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_86.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TupleChainBoundaryFormula
import Definitions.hex_8f.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ConeHomotopyBoundaryFormula
import Definitions.hex_41.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LeftMulChainChainHomotopic
import Definitions.hex_91.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrismMul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_88.hex_18.Thm_UpperTheory_V_ZK_hbd_cone
import Theorems.hex_d5.hex_b7.Thm_UpperTheory_V_ZK_hbd_cone_zero
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
import Theorems.hex_c9.hex_96.Thm_UpperTheory_coneHomotopy_boundary_formula
import Theorems.hex_bc.hex_c8.Thm_UpperTheory_leftMulChain_chainHomotopic
import Theorems.hex_44.hex_c5.Thm_UpperTheory_tupleChain_boundary_formula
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single


section
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
namespace UpperTheory.V.ZK.PM
variable (A : Type) [CommRing A] {G : Type} [Group G]
private theorem single_eq_cone (m : ℕ) (x : Fin (m + 1) → G) :
    (Finsupp.single x 1 : Ch A G (m + 1)) =
      cone A (x 0) m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1) := by
  simp [cone, Finsupp.mapDomain_single]
private theorem ext_cone {m : ℕ} {B : Type} [AddCommGroup B] [Module A B] (f g : Ch A G (m + 1) →ₗ[A] B)
    (h : ∀ a y, f (cone A a m y) = g (cone A a m y)) : f = g := by
  refine Finsupp.lhom_ext fun x b => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, single_eq_cone, h]
private theorem hbd_cone_zero (a : G) (y : Ch A G 0) : hbd A G 0 (cone A a 0 y) = y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => rw [map_add, map_add, h1, h2]
  | single x b =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    simp [cone, hbd.eq_1, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
private theorem hbd_cone (a : G) (m : ℕ) (y : Ch A G (m + 1)) :
    hbd A G (m + 1) (cone A a (m + 1) y) = y - cone A a m (hbd A G m y) := by
  have e2 : hbd A G (m + 1) = Finsupp.linearCombination A fun x =>
      (Finsupp.single (Fin.tail x) 1 : Ch A G (m + 1)) - cone A (x 0) m (hbd A G m (Finsupp.single (Fin.tail x) 1)) :=
    hbd.eq_2 A G m
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2] <;> abel
  | single x b =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, ← smul_sub]
    congr 1
    rw [e2]
    simp [cone, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
private theorem hp_cone (k a : G) (m : ℕ) (y : Ch A G m) :
    hp A k (m + 1) (cone A a m y) = cone A a (m + 1) (rmul A k (m + 1) (cone A a m y) - hp A k m y) := by
  have e : hp A k (m + 1) = Finsupp.linearCombination A fun x =>
      cone A (x 0) (m + 1) (rmul A k (m + 1) (Finsupp.single x 1) - hp A k m (Finsupp.single (Fin.tail x) 1)) :=
    hp.eq_2 A k m
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, map_sub, h1, h2] <;> abel
  | single x b =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, ← smul_sub]
    congr 1
    have hc : cone A a m (Finsupp.single x 1) = Finsupp.single (Fin.cons a x) 1 := by
      simp [cone, Finsupp.mapDomain_single]
    rw [hc, e, Finsupp.linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons]
private theorem hd_cone (k k' a : G) (m : ℕ) (y : Ch A G m) :
    hd A k k' (m + 1) (cone A a m y) =
      cone A a (m + 2) (hp A k' (m + 1) (rmul A k (m + 1) (cone A a m y)) + hd A k k' m y) := by
  have e : hd A k k' (m + 1) = Finsupp.linearCombination A fun x =>
      cone A (x 0) (m + 2) (hp A k' (m + 1) (rmul A k (m + 1) (Finsupp.single x 1)) +
        hd A k k' m (Finsupp.single (Fin.tail x) 1)) :=
    hd.eq_2 A k k' m
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2] <;> abel
  | single x b =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, ← smul_add]
    congr 1
    have hc : cone A a m (Finsupp.single x 1) = Finsupp.single (Fin.cons a x) 1 := by
      simp [cone, Finsupp.mapDomain_single]
    rw [hc, e, Finsupp.linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons]
private theorem rmul_cone (k a : G) (m : ℕ) (y : Ch A G m) :
    rmul A k (m + 1) (cone A a m y) = cone A (a * k) m (rmul A k m y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single x b =>
    simp only [rmul, cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
private theorem rmul_rmul (k k' : G) (m : ℕ) (y : Ch A G m) :
    rmul A k' m (rmul A k m y) = rmul A (k * k') m y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single x b => simp [rmul, Finsupp.mapDomain_single, mul_assoc]
private theorem hbd_rmul (k : G) (m : ℕ) (y : Ch A G (m + 1)) :
    hbd A G m (rmul A k (m + 1) y) = rmul A k m (hbd A G m y) := by
  induction m with
  | zero =>
    refine LinearMap.congr_fun (ext_cone A ((hbd A G 0).comp (rmul A k 1))
      ((rmul A k 0).comp (hbd A G 0)) fun a w => ?_) y
    simp only [LinearMap.comp_apply]
    rw [rmul_cone, hbd_cone_zero, hbd_cone_zero]
  | succ m ih =>
    refine LinearMap.congr_fun (ext_cone A ((hbd A G (m + 1)).comp (rmul A k (m + 1 + 1)))
      ((rmul A k (m + 1)).comp (hbd A G (m + 1))) fun a w => ?_) y
    simp only [LinearMap.comp_apply]
    rw [rmul_cone, hbd_cone, hbd_cone, ih, map_sub, rmul_cone]
private theorem hbd_hp (k : G) (m : ℕ) (y : Ch A G (m + 1)) :
    hbd A G (m + 1) (hp A k (m + 1) y) = rmul A k (m + 1) y - y - hp A k m (hbd A G m y) := by
  induction m with
  | zero =>
    have r0 : ∀ w : Ch A G 0, rmul A k 0 w = w := fun w => by
      simp only [rmul, Finsupp.lmapDomain_apply]
      rw [show (fun (x : Fin 0 → G) (i : Fin 0) => x i * k) = id from funext fun x => funext fun i => i.elim0,
        Finsupp.mapDomain_id]
    refine LinearMap.congr_fun (ext_cone A ((hbd A G 1).comp (hp A k 1))
      (rmul A k 1 - LinearMap.id - (hp A k 0).comp (hbd A G 0)) fun a w => ?_) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hp_cone, hbd_cone, hp.eq_1, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, sub_zero,
      rmul_cone, hbd_cone_zero, r0]
  | succ m ih =>
    refine LinearMap.congr_fun (ext_cone A ((hbd A G (m + 1 + 1)).comp (hp A k (m + 1 + 1)))
      (rmul A k (m + 1 + 1) - LinearMap.id - (hp A k (m + 1)).comp (hbd A G (m + 1))) fun a w => ?_) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hp_cone, hbd_cone, map_sub, map_sub, hbd_rmul, hbd_cone, ih]
    simp only [map_sub, hp_cone]
    abel
private theorem hbd_hd (k k' : G) (m : ℕ) (y : Ch A G (m + 1)) :
    hbd A G (m + 2) (hd A k k' (m + 1) y) = hd A k k' m (hbd A G m y) -
      (hp A (k * k') (m + 1) y - hp A k (m + 1) y - hp A k' (m + 1) (rmul A k (m + 1) y)) := by
  induction m with
  | zero =>
    refine LinearMap.congr_fun (ext_cone A ((hbd A G (0 + 2)).comp (hd A k k' (0 + 1)))
      ((hd A k k' 0).comp (hbd A G 0) - (hp A (k * k') (0 + 1) - hp A k (0 + 1) - (hp A k' (0 + 1)).comp (rmul A k (0 + 1))))
      fun a w => ?_) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    simp only [hd_cone, hbd_cone, map_add, map_sub, hbd_hp, rmul_rmul, hbd_rmul, hbd_cone_zero, hd.eq_1, hp.eq_1,
      LinearMap.zero_apply, hp_cone, sub_zero, map_zero, add_zero]
    abel
  | succ m ih =>
    refine LinearMap.congr_fun (ext_cone A ((hbd A G (m + 1 + 2)).comp (hd A k k' (m + 1 + 1)))
      ((hd A k k' (m + 1)).comp (hbd A G (m + 1)) - (hp A (k * k') (m + 1 + 1) - hp A k (m + 1 + 1) -
        (hp A k' (m + 1 + 1)).comp (rmul A k (m + 1 + 1)))) fun a w => ?_) y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    simp only [hd_cone, hbd_cone, map_add, map_sub, hbd_hp, rmul_rmul, hbd_rmul, ih, hp_cone]
    abel
private theorem pr_rmul (k : G) (m : ℕ) (y : Ch A G (m + 1)) :
    pr A G m (rmul A k (m + 1) y) = cm A (MulAut.conj k⁻¹).toMonoidHom m (pr A G m y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single x b =>
    simp only [pr, rmul, cm, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    funext i
    simp [MulAut.conj_apply, mul_assoc]
private theorem pr_sec (m : ℕ) (z : Ch A G m) : pr A G m (sec A G m z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single x b =>
    simp only [pr, sec, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Fin.partialProd_right_inv]
private theorem hd_sec_pr (k k' : G) (m : ℕ) (y : Ch A G (m + 1)) :
    pr A G (m + 2) (hd A k k' (m + 1) (sec A G m (pr A G m y))) = pr A G (m + 2) (hd A k k' (m + 1) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single x b =>
    have hs : sec A G m (pr A G m (Finsupp.single x b)) = lmul A (x 0)⁻¹ (m + 1) (Finsupp.single x b) := by
      simp only [pr, sec, lmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
      funext i
      have h := congrFun (Fin.partialProd_left_inv x) i
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [eq_inv_mul_iff_mul_eq]
      exact h
    rw [hs, UpperTheory.leftMulChain_chainHomotopic]
end UpperTheory.V.ZK.PM
end

set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
open UpperTheory.V.ZK.PM
namespace UpperTheory.V.ZK
theorem _root_.solution :
    UpperTheory.V.ZK.SPrismMul := by
  intro A _ G _ k k' m z hz
  have hz' : pr A G (m + 1) (sec A G (m + 1) z) = z := pr_sec A (m + 1) z
  set y := sec A G (m + 1) z
  have h0 : pr A G (m + 1 + 1) (hd A k k' (m + 1) (PM.hbd A G (m + 1) y)) = 0 := by
    rw [← hd_sec_pr, ← UpperTheory.tupleChain_boundary_formula, hz', hz, map_zero, map_zero, map_zero]
  have hX := hbd_hd A k k' (m + 1) y
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at hX
  refine LinearMap.mem_range.mpr ⟨-(pr A G (m + 1 + 2) (hd A k k' (m + 1 + 1) y)), ?_⟩
  rw [← hz', ← pr_rmul, ← UpperTheory.coneHomotopy_boundary_formula, ← UpperTheory.coneHomotopy_boundary_formula, ← UpperTheory.coneHomotopy_boundary_formula, ← map_sub, ← map_sub, hX,
    map_sub, h0, ← UpperTheory.tupleChain_boundary_formula, zero_sub, map_neg]
end UpperTheory.V.ZK
