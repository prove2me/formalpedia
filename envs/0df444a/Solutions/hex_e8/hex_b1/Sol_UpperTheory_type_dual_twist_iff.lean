-- Prove2me | solution 1 for UpperTheory.type_dual_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:48.90663+00:00
-- url     : https://prove2.me/submissions/15b65bf1-fd84-4c9c-bbd0-ed841e524f53

import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_c8.hex_26.Thm_UpperTheory_V_Loc_cycFacts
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Loc UpperTheory.V.Lit
section
open TensorProduct GlobalTheory.Pst Polynomial Matrix
private theorem zpow_fix {Q R : Type} [Field Q] [CommRing R] [Algebra Q R] (f : R →ₐ[Q] R) (T : Rˣ) (c : Qˣ)
    (h : f (T : R) = (c : Q) • T) (m : ℤ) :
    ((c ^ m : Qˣ) : Q) • f ((T ^ (-m) : Rˣ) : R) = ((T ^ (-m) : Rˣ) : R) := by
  have e : Units.map (f : R →* R) T = Units.map (algebraMap Q R : Q →* R) c * T := by
    ext; simpa [Algebra.smul_def] using h
  have e' : Units.map (algebraMap Q R : Q →* R) (c ^ m) * Units.map (f : R →* R) (T ^ (-m)) = T ^ (-m) := by
    rw [map_zpow, map_zpow, e, mul_zpow, ← mul_assoc, ← _root_.zpow_add]; simp
  rw [Algebra.smul_def]
  exact congrArg Units.val e'
private theorem exists_phi {Q B R : Type} [Field Q] [CommRing B] [Algebra Q B] [CommRing R] [Algebra Q R]
    (n : ℕ) (u : Rˣ) :
    ∃ Φ : (Fin n → B) ⊗[Q] R ≃ₗ[Q] ((Fin n → B) →ₗ[B] B ⊗[Q] R),
      ∀ v r w, Φ (v ⊗ₜ r) w = (v ⬝ᵥ w) ⊗ₜ ((u : R) * r) := by
  refine ⟨(LinearEquiv.lTensor (Fin n → B) (u.mulLeftLinearEquiv Q R)).trans
    ((TensorProduct.piLeft Q R (fun _ : Fin n => B)).trans ((Pi.basisFun B (Fin n)).constr Q)), fun v r w => ?_⟩
  simp [Module.Basis.constr_apply_fintype, dotProduct, sum_tmul, smul_tmul', mul_comm, TensorProduct.piLeft]
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {B : Type} [CommRing B] [Algebra ℚ_[l] B]
private theorem transfer {V W : Type} [AddCommGroup V] [Module B V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] B V]
    [AddCommGroup W] [Module B W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] B W]
    (ρ : Representation B ↥(GK K) V) (σ : Representation B ↥(GK K) W)
    (Φ : V ⊗[ℚ_[l]] Bst (PP l) ≃+ (W →ₗ[B] B ⊗[ℚ_[l]] Bst (PP l)))
    (h1 : ∀ (g : ↥(GK K)) x, Φ (stRep (PP l) (resCoef ℚ_[l] ρ) g x) =
      (actBst (g : GQ l)).comp ((Φ x).comp (σ g⁻¹)))
    (h2 : ∀ c x, Φ (Thick.sm V (Bst (PP l)) c x) = (LinearMap.mulLeft B (toSt c)).comp (Φ x))
    (n : ℕ) (t : ↥(GK K) → B) : TypeSt K ρ n t ↔ TypeLit K σ n t := by
  have h3 : ∀ x, x ∈ Dpst (PP l) (resCoef ℚ_[l] ρ) ↔ Φ x ∈ DpstHom K σ := by
    intro x
    rw [mem_Dpst]
    refine exists_congr fun K' => forall_congr' fun g => imp_congr_right fun _ => ?_
    rw [← Φ.injective.eq_iff, h1]
    constructor
    · intro h v
      conv_lhs => rw [← h]
      simp
    · intro h
      ext1 v
      simp [← h]
  have h4 : ∀ (y : V ⊗[ℚ_[l]] Bst (PP l)) (c : Fin n → B ⊗[ℚ_[l]] ↥(MaximalUnramifiedExtension l)) (x : Fin n → V ⊗[ℚ_[l]] Bst (PP l)),
      y = ∑ a, Thick.sm V (Bst (PP l)) (c a) (x a) ↔
        Φ y = ∑ a, (LinearMap.mulLeft B (toSt (c a))).comp (Φ (x a)) := by
    intro y c x
    rw [← Φ.injective.eq_iff, map_sum]
    simp only [h2]
  unfold TypeSt TypeLit
  refine (Equiv.piCongrRight fun _ : Fin n => Φ.toEquiv).exists_congr fun x => ?_
  refine and_congr (forall_congr' fun a => h3 _) (and_congr ?_ ?_)
  · refine Φ.toEquiv.forall_congr fun y => imp_congr (h3 _) (existsUnique_congr fun c => h4 _ _ _)
  · refine forall_congr' fun γ => imp_congr_right fun _ => forall_congr' fun M => imp_congr_left
      (forall_congr' fun b => ?_)
    rw [h4 _ (fun a => M a b), h1]
    rfl
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Loc UpperTheory.V.Lit
open TensorProduct GlobalTheory.Pst Polynomial Matrix
namespace UpperTheory
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] (n : ℕ) (ρ : ↥(GK K) →* GL (Fin n) B) (a : ℤ) (t : ↥(GK K) → B), TypeSt K (colRep ρ) n t ↔ TypeLit K (colRep (dualTw (((cycA l l B).comp (GK K).subtype) ^ (-a)) ρ)) n t := by
  intro l _ K B _ _ _ _ n ρ a t
  let T : (Bst (PP l))ˣ := Units.map (C : (PP l).R.B →+* Bst (PP l)) (isUnit_tB (PP l)).unit
  have hT : (T : Bst (PP l)) = C (PP l).tB := rfl
  have hu : ∀ g : GQ l, (((PP l).χQ g ^ a : ℚ_[l]ˣ) : ℚ_[l]) • actSt (PP l) g ((T ^ (-a) : (Bst (PP l))ˣ) : Bst (PP l)) =
      ((T ^ (-a) : (Bst (PP l))ˣ) : Bst (PP l)) :=
    fun g => zpow_fix (actSt (PP l) g) T ((PP l).χQ g) (by rw [hT, actSt_C, smul_C, localPrime_galoisAction_periodT]) a
  have hχ : ∀ g : GQ l, cycA l l B g = Units.map (algebraMap ℚ_[l] B : ℚ_[l] →* B) ((PP l).χQ g) := by
    intro g
    ext
    simp only [cycA, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, (cycFacts l l).2.2 g]
    exact IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] B _
  have hχ' : ∀ g : ↥(GK K), (((((cycA l l B).comp (GK K).subtype) ^ (-a)) g⁻¹ : Bˣ) : B) =
      algebraMap ℚ_[l] B (((PP l).χQ g ^ a : ℚ_[l]ˣ) : ℚ_[l]) := by
    intro g
    rw [map_inv, MonoidHom.zpow_apply, _root_.zpow_neg, inv_inv, MonoidHom.comp_apply, hχ, ← map_zpow]
    rfl
  generalize T ^ (-a) = u at hu
  generalize ((cycA l l B).comp (GK K).subtype) ^ (-a) = χ at hχ'
  obtain ⟨Φ, hΦ⟩ := exists_phi (Q := ℚ_[l]) (B := B) n u
  refine transfer _ _ Φ.toAddEquiv (fun g x => ?_) (fun c x => ?_) n t
  · change Φ _ = (actBst (g : GQ l)).comp ((Φ x).comp _)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]
    | tmul v b =>
      refine LinearMap.ext fun w => ?_
      have e : colRep (dualTw χ ρ) g⁻¹ w = (χ g⁻¹ : B) • ((ρ g : Matrix (Fin n) (Fin n) B)ᵀ *ᵥ w) := by
        simp [colRep, dualTw, Matrix.smul_mulVec]
      have e' : resCoef ℚ_[l] (colRep ρ) g v = (ρ g : Matrix (Fin n) (Fin n) B) *ᵥ v := rfl
      rw [stRep_tmul, hΦ, LinearMap.comp_apply, LinearMap.comp_apply, hΦ, e, e', hχ', actBst,
        AlgebraTensorModule.map_tmul, dotProduct_smul, algebraMap_smul, LinearMap.id_apply, smul_tmul,
        LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_mul, ← smul_mul_assoc, hu,
        dotProduct_mulVec, vecMul_transpose]
  · change Φ _ = (LinearMap.mulLeft B (toSt c)).comp (Φ x)
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add]
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, add_mul]
    | tmul p k =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]
    | tmul v b =>
      refine LinearMap.ext fun w => ?_
      rw [Thick.sm_tmul, hΦ, LinearMap.comp_apply, hΦ, LinearMap.mulLeft_apply, toSt,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_dotProduct,
        Algebra.smul_def k, mul_left_comm]
      rfl
end UpperTheory
