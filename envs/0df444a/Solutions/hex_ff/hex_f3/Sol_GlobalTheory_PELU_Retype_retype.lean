-- Prove2me | solution 1 for GlobalTheory.PELU.Retype.retype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:29:42.275092+00:00
-- url     : https://prove2.me/submissions/6658ac3e-97f2-4a9f-8dfb-5d8070c5b96e

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
import Theorems.hex_f1.hex_fa.Thm_GlobalTheory_PELU_Retype_dOn_det
import Theorems.hex_6e.hex_c7.Thm_GlobalTheory_PELU_Retype_dOn_inv
import Theorems.hex_c7.hex_fa.Thm_GlobalTheory_PELU_Retype_dOn_mul
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_PELU_Retype_restr_mul
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_PELU_Retype_apply_eq_mulVec
import Theorems.hex_bd.hex_e5.Thm_GlobalTheory_PELU_Retype_perM_mul_actM
import Theorems.hex_46.hex_41.Thm_GlobalTheory_PELU_Retype_apply_smul_eq
import Theorems.hex_88.hex_44.Thm_GlobalTheory_PELU_Retype_perM_surj
import Theorems.hex_39.hex_9a.Thm_GlobalTheory_PELU_Retype_exists_rinv
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_23.hex_87.Thm_GlobalTheory_T_gram_re_posDef_adjoint_period
import Theorems.hex_7f.hex_81.Thm_GlobalTheory_T_holomorphic_family_conj_constant
import Theorems.hex_da.hex_4b.Thm_GlobalTheory_T_isSemisimpleRing_of_posDef_adjoint_closed
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.PELU GlobalTheory.PELU.Retype
namespace GlobalTheory.PELU.Retype
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (D : PLat O bar) (m : ℕ) (B : Set (Fin m → ℂ)) (b₀ : Fin m → ℂ) (P : (Fin m → ℂ) → (D.La →+ (Fin g → ℂ))), IsOpen B → b₀ ∈ B → (∀ x, DifferentiableOn ℂ (fun b => P b x) B) → IsPeriod D ρ (P b₀) → (∀ b ∈ B, Submodule.span ℝ (Set.range (P b)) = ⊤ ∧ ∀ a : O, ∃ M : Matrix (Fin g) (Fin g) ℂ, ∀ x, P b (a • x) = M *ᵥ P b x) → ∃ (B' : Set (Fin m → ℂ)) (h : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ), IsOpen B' ∧ b₀ ∈ B' ∧ B' ⊆ B ∧ h b₀ = 1 ∧ (∀ i j, DifferentiableOn ℂ (fun b => h b i j) B') ∧ ∀ b ∈ B', IsUnit (h b) ∧ ∀ (a : O) x, h b *ᵥ P b (a • x) = ρ a *ᵥ (h b *ᵥ P b x) := by
  intro O _ bar g ρ D m B b₀ P hB hb₀ hPd hper hBP
  classical
  let e : Module.Basis (Fin (Module.finrank ℤ D.La)) ℤ D.La := Module.finBasis ℤ D.La
  let S := actAlg D e
  let V : (Fin m → ℂ) → Matrix (Fin g) (Fin (Module.finrank ℤ D.La)) ℂ := fun b => perM D e (P b)
  have hVd : ∀ i j, DifferentiableOn ℂ (fun b => V b i j) B := fun i j =>
    (differentiableOn_pi.1 (hPd (e j))) i
  have hSV : ∀ b ∈ B, ∀ s ∈ S, ∃ M : Matrix (Fin g) (Fin g) ℂ, V b * s = M * V b := by
    intro b hb s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨M, hM⟩ := (hBP b hb).2 a
      refine ⟨M, ?_⟩
      show perM D e (P b) * actM D e ℂ a = M * perM D e (P b)
      rw [perM_mul_actM]
      ext i j
      simp [perM, hM, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    | algebraMap c =>
      refine ⟨algebraMap ℂ _ c, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      exact ⟨M + N, by rw [Matrix.mul_add, hM, hN, Matrix.add_mul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      exact ⟨M * N, by rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hN, Matrix.mul_assoc]⟩
  obtain ⟨R₀, hR₀⟩ := exists_rinv (V b₀) (perM_surj D e (P b₀) hper.2.2.2.1)
  let W : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun b => V b * R₀
  have hWd : ∀ i j, DifferentiableOn ℂ (fun b => W b i j) B :=
    dOn_mul V (fun _ => R₀) hVd (fun _ _ => differentiableOn_const _)
  let B' := B ∩ (fun b => (W b).det) ⁻¹' {0}ᶜ
  have hB'o : IsOpen B' := (dOn_det W hWd).continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton
  have hdet : ∀ b ∈ B', (W b).det ≠ 0 := fun b hb => hb.2
  have hb₀' : b₀ ∈ B' := by
    refine ⟨hb₀, ?_⟩
    show (V b₀ * R₀).det ≠ 0
    rw [hR₀, Matrix.det_one]
    exact one_ne_zero
  let R : (Fin m → ℂ) → Matrix (Fin (Module.finrank ℤ D.La)) (Fin g) ℂ := fun b => R₀ * (W b)⁻¹
  have hVR : ∀ b ∈ B', V b * R b = 1 := fun b hb => by
    show V b * (R₀ * (W b)⁻¹) = 1
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet b hb))
  let F : (Fin m → ℂ) → (S →ₐ[ℂ] Matrix (Fin g) (Fin g) ℂ) := fun b =>
    if hb : b ∈ B' then restr (V b) (R b) S (hVR b hb) (hSV b hb.1)
    else restr (V b₀) (R b₀) S (hVR b₀ hb₀') (hSV b₀ hb₀)
  have hF : ∀ b (hb : b ∈ B'), F b = restr (V b) (R b) S (hVR b hb) (hSV b hb.1) := fun b hb => dif_pos hb
  have hFd : ∀ a i j, DifferentiableOn ℂ (fun b => F b a i j) B' := by
    intro a i j
    refine DifferentiableOn.congr (f := fun b => (V b * a.1 * R b) i j) ?_ ?_
    · refine dOn_mul (fun b => V b * a.1) R ?_ ?_ i j
      · exact dOn_mul V (fun _ => a.1) (fun i j => (hVd i j).mono Set.inter_subset_left)
          (fun _ _ => differentiableOn_const _)
      · exact dOn_mul (fun _ => R₀) (fun b => (W b)⁻¹) (fun _ _ => differentiableOn_const _)
          (dOn_inv W (fun i j => (hWd i j).mono Set.inter_subset_left) hdet)
    · intro b hb
      rw [hF b hb]
      rfl
  obtain ⟨Q, hQh, hQp, hQa⟩ := GlobalTheory.T.gram_re_posDef_adjoint_period O bar g ρ D (P b₀) _ e hper
  have hcl : ∀ x ∈ S, ∃ y ∈ S, Q * y = xᴴ * Q := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨actM D e ℂ (bar a), Algebra.subset_adjoin ⟨bar a, rfl⟩, hQa a⟩
    | algebraMap c =>
      refine ⟨algebraMap ℂ _ (star c), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one]
      simp
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨v, hv, hv'⟩ := hy
      exact ⟨u + v, S.add_mem hu hv, by rw [Matrix.mul_add, hu', hv', Matrix.conjTranspose_add, Matrix.add_mul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨v, hv, hv'⟩ := hy
      exact ⟨v * u, S.mul_mem hv hu, by
        rw [← Matrix.mul_assoc, hv', Matrix.mul_assoc, hu', Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
  haveI : IsSemisimpleRing S := GlobalTheory.T.isSemisimpleRing_of_posDef_adjoint_closed _ Q S hQh hQp hcl
  obtain ⟨B'', h, hB''o, hb₀'', hB''sub, hh1, hhd, hhu⟩ := GlobalTheory.T.holomorphic_family_conj_constant S g m B' b₀ F hB'o hb₀' hFd
  refine ⟨B'', fun b => (h b)⁻¹, hB''o, hb₀'', hB''sub.trans Set.inter_subset_left, by simp [hh1], ?_, ?_⟩
  · exact dOn_inv h hhd (fun b hb => ((Matrix.isUnit_iff_isUnit_det _).1 (hhu b hb).1).ne_zero)
  · intro b hb
    obtain ⟨hu, hconj⟩ := hhu b hb
    have hbB' := hB''sub hb
    have hud : IsUnit (h b).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
    refine ⟨Matrix.isUnit_nonsing_inv_iff.2 hu, fun a x => ?_⟩
    let s : S := ⟨actM D e ℂ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
    have h1 : F b s * V b = V b * actM D e ℂ a := by
      rw [hF b hbB']
      exact restr_mul _ _ _ _ _ s
    have h2 : F b₀ s = ρ a := by
      have e1 : F b₀ s * V b₀ = ρ a * V b₀ := by
        rw [hF b₀ hb₀', restr_mul]
        show perM D e (P b₀) * actM D e ℂ a = ρ a * perM D e (P b₀)
        rw [perM_mul_actM]
        ext i j
        simp [perM, hper.1 a, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      calc F b₀ s = F b₀ s * V b₀ * R₀ := by rw [Matrix.mul_assoc, hR₀, Matrix.mul_one]
        _ = ρ a * V b₀ * R₀ := by rw [e1]
        _ = ρ a := by rw [Matrix.mul_assoc, hR₀, Matrix.mul_one]
    have h3 : (h b)⁻¹ * F b s = ρ a * (h b)⁻¹ := by
      have hc := hconj s
      rw [h2] at hc
      have hi : h b * (h b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hud
      have hi' : (h b)⁻¹ * h b = 1 := Matrix.nonsing_inv_mul _ hud
      calc (h b)⁻¹ * F b s = (h b)⁻¹ * (F b s * h b) * (h b)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one]
        _ = (h b)⁻¹ * (h b * ρ a) * (h b)⁻¹ := by rw [hc]
        _ = ρ a * (h b)⁻¹ := by rw [← Matrix.mul_assoc (h b)⁻¹, hi', Matrix.one_mul]
    rw [apply_smul_eq D e (P b) a x, apply_eq_mulVec D e (P b) x, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    congr 1
    change (h b)⁻¹ * (V b * actM D e ℂ a) = ρ a * (h b)⁻¹ * V b
    rw [← h1, ← Matrix.mul_assoc, h3]
end GlobalTheory.PELU.Retype
