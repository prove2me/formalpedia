-- Prove2me | solution 1 for GlobalTheory.TransUnit.Laws.mul_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:49:10.35155+00:00
-- url     : https://prove2.me/submissions/062e09f2-5f0a-411c-b88e-719d795571b8

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativity
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_TransUnit_Laws_lineCoeffCubic_mem
import Theorems.hex_68.hex_17.Thm_GlobalTheory_TransUnit_Laws_quadQ_mem
import Theorems.hex_49.hex_91.Thm_P2M_GlobalTheory_TransUnit_Laws_cube_eq__1229566ba55f
import Theorems.hex_35.hex_3b.Thm_P2M_GlobalTheory_TransUnit_Laws_cube_eq__cd0945d409da
import Theorems.hex_e5.hex_62.Thm_GlobalTheory_TransUnit_Laws_lam_one_left
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_2c.hex_44.Thm_GlobalTheory_TransUnit_map_lineCoeffCubic
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_TransUnit_quadQ_map
import Theorems.hex_2e.hex_0d.Thm_GlobalTheory_TransUnit_quadQ_of_diff
import Theorems.hex_8b.hex_ab.Thm_GlobalTheory_TransUnit_quadQ_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.Laws
variable {Γ₀ Γ F U I : Type} [CommGroup Γ₀] [CommGroup Γ] [CommGroup F] [CommGroup U]
variable (P : I → (Γ₀ →* Γ)) (b : Γ₀ → F) (w₀ : Γ₀ →* Γ₀) {w : Γ → Γ} (hw : ∀ i x, w (P i x) = P i (w₀ x))
  (M : Subgroup (F × (I → U))) (hM : ∀ q ∈ M, q.1 = 1 → ∀ i j, q.2 i = q.2 j)
  {θ : Γ → Γ → Γ → U} (C : IsCub θ) {ρ : Γ → U}
  (hθ : ∀ x y z, (cube b x y z, fun i => θ (P i x) (P i y) (P i z)) ∈ M)
  (hρ : ∀ x, (b x * (lam b x (w₀ x))⁻¹, fun i => ρ (P i x)) ∈ M)
  {X Y : Γ₀} (hs : ∀ x y, ∃ i, P i X = x ∧ P i Y = y) (k : ℕ)
include hw hM C hθ hρ hs
namespace GlobalTheory.TransUnit.Laws
theorem _root_.solution {φ : Γ → U} {a₀ : Γ₀} {a : Γ} (ha : ∀ i, P i a₀ = a)
    (hφ : ∀ x, (b x ^ k * (b (a₀ * x) ^ k)⁻¹, fun i => φ (P i x)) ∈ M) (x y : Γ) :
    φ (x * y) * φ 1 * (c3 ρ x y a / ρ 1 * quadQ θ θ w x y a) ^ k = φ x * φ y := by
  let θ' := fun x y z => ((cube b x y z, fun i => θ (P i x) (P i y) (P i z)) : F × (I → U))
  let ρ' := fun x => ((b x * (lam b x (w₀ x))⁻¹, fun i => ρ (P i x)) : F × (I → U))
  have hq := M.div_mem (M.mul_mem (M.mul_mem (hφ (X * Y)) (hφ 1)) (M.pow_mem (M.mul_mem
    (M.div_mem (lineCoeffCubic_mem M hρ X Y a₀) (hρ 1)) (quadQ_mem M hθ w₀ X Y a₀)) k)) (M.mul_mem (hφ X) (hφ Y))
  have e₁ : (quadQ θ' θ' w₀ X Y a₀).1 = c3 (fun x => lam b x (w₀ x)) X Y a₀ :=
    (quadQ_of_diff w₀ (cube_eq₁ b) (cube_eq₂ b) X Y a₀).trans (by rw [quadQ_one, _root_.one_mul])
  have e₂ : ∀ i, (quadQ θ' θ' w₀ X Y a₀).2 i = quadQ θ θ w (P i X) (P i Y) (P i a₀) := fun i =>
    (quadQ_map (P i) ((Pi.evalMonoidHom (fun _ => U) i).comp (MonoidHom.snd F _)) (p₁ := θ') (p₂ := θ') (hw i)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) X Y a₀).symm
  have e₃ : (c3 ρ' X Y a₀).1 = c3 (fun x => b x * (lam b x (w₀ x))⁻¹) X Y a₀ := rfl
  have e₄ : ∀ i, (c3 ρ' X Y a₀).2 i = c3 ρ (P i X) (P i Y) (P i a₀) := fun i =>
    (map_lineCoeffCubic (P i) ((Pi.evalMonoidHom (fun _ => U) i).comp (MonoidHom.snd F _)) (q := ρ') (fun _ => rfl) X Y a₀).symm
  obtain ⟨i, hi, hi'⟩ := hs x y
  obtain ⟨j, hj, hj'⟩ := hs 1 1
  have w₁ : w 1 = 1 := by simpa only [map_one] using hw i 1
  have h := hM _ hq (by
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_div]
    rw [e₁, e₃, lam_one_left, _root_.mul_one a₀, mul_comm a₀, mul_comm a₀, mul_comm a₀]
    apply Additive.ofMul.injective
    simp only [c3, ofMul_mul, ofMul_div, ofMul_inv, ofMul_one, ofMul_pow]
    module) i j
  simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_div, Pi.mul_apply, Pi.pow_apply, Pi.div_apply] at h
  rw [e₂, e₂, e₄, e₄] at h
  simp only [map_mul, map_one, hi, hi', hj, hj', ha] at h
  refine div_eq_one.1 (h.trans ?_)
  simp only [quadQ, quadT, c3, w₁, C.face, C.face₂, _root_.mul_one, _root_.one_mul, div_one]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_one, ofMul_pow]
  module
end GlobalTheory.TransUnit.Laws
