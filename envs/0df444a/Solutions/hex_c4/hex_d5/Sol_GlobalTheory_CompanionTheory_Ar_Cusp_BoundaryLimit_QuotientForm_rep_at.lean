-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.rep_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:22:41.456128+00:00
-- url     : https://prove2.me/submissions/dc58ec0c-3405-4f28-b39f-003ecd3d85a2

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_df.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_M_det
import Theorems.hex_8e.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_pr_Y_compInv
import Theorems.hex_34.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_compInv_symm
import Theorems.hex_92.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_compInv_kill
import Theorems.hex_28.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_mul
import Theorems.hex_17.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_one
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_transpose
import Theorems.hex_3f.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_star_kappa_mulVec
import Theorems.hex_01.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_mulVec_ofReal
import Theorems.hex_6e.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_dot_adj
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_conj_form
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_compress
import Theorems.hex_3c.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_compInv_congr
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_pr_kills
import Theorems.hex_30.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_riemann_real
import Theorems.hex_b3.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_rad_coords
import Theorems.hex_b3.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_span_mem
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_zero
import Theorems.hex_35.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_form_coords
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_uCo_mk
import Theorems.hex_7e.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_vCo_mk
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] {L : Flat.LogPeriods n a g Λ}
  {bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ} {A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {c ρ : ℝ} {Pr : Matrix (Fin g) (Fin g) ℝ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution (hC : IsChart L bas A T0 B c ρ) (hK : IsKerProj (∑ j, B j) Pr) {w : Fin n → ℂ}
    (hw : w ∈ logCover L.a_le) (hd : (A (expCover a w)).det ≠ 0) (y : Fin g → ℂ) :
    ∃ p : Fin g → ℂ, p - y ∈ Submodule.span ℂ {u | ∃ x : chartW bas B,
        (∀ x' : chartW bas B, L.E x x' = 0) ∧ u = L.P w x} ∧
      (∀ x : chartW bas B, (∀ x' : chartW bas B, L.E x x' = 0) →
        p ⬝ᵥ L.H (expCover a w) *ᵥ star (L.P w x) = 0) ∧
      ∀ y' : Fin g → ℂ, y' ⬝ᵥ L.H (expCover a w) *ᵥ star p =
        y' ⬝ᵥ chartQ Pr A T0 (expCover a w) *ᵥ star y := by
  have hB := hC.B_psd
  have hform := form_coords bas L.E hC.form L.alt
  set Am := A (expCover a w) with hAm
  set Hm := L.H (expCover a w) with hHm
  set τ := tauAt L.a_le T0 B w with hτ
  set Y := τ.map Complex.im with hYdef
  have hYpd : Y.PosDef := hC.im_pos w hw
  have hunit : IsUnit (Amᵀ).det := Ne.isUnit (by rwa [det_transpose])
  have hunit' : IsUnit Am.det := Ne.isUnit hd
  have hunitH : IsUnit (Amᴴ).det := Ne.isUnit (by rw [det_conjTranspose]; exact star_ne_zero.2 hd)
  have hrel : ∀ u u' v v' : Fin g → ℤ, ((cst u + τ *ᵥ cst v) ⬝ᵥ (Am * Hm * Amᴴ) *ᵥ
      star (cst u' + τ *ᵥ cst v')).im = ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ) := by
    intro u u' v v'
    have h1 := L.im w hw (mk bas u v) (mk bas u' v')
    rw [hC.per w hw, hC.per w hw, conj_form, hform] at h1
    simp only [uCo_mk, vCo_mk] at h1
    exact h1
  obtain ⟨R, hGR, hRY⟩ := riemann_real τ _ hrel
  have hYR : Y * R = 1 := mul_eq_one_comm.1 hRY
  have hYT : Yᵀ = Y := by
    rw [hYdef, ← Matrix.transpose_map, hC.sym w hw]
  have hMd : (Pr * Y * Pr + (1 - Pr)).det ≠ 0 := M_det hK.1 hK.2.1 fun v _ h => by
    by_contra hv
    have h1 := hYpd.dotProduct_mulVec_pos hv
    rw [star_trivial, h] at h1
    exact lt_irrefl _ h1
  set G' := compInv Pr Y with hG'
  have hPYG : Pr * Y * G' = Pr := pr_Y_compInv hK.1 hMd
  have hG'T : G'ᵀ = G' := compInv_symm hK.2.1 hYT
  have hcomp : G' = compInv Pr ((T0 (expCover a w)).map Complex.im) :=
    compInv_congr (compress hB hK (T0 (expCover a w))
      (fun j => w (Fin.castLE L.a_le j) / (2 * Real.pi * Complex.I)))
  have hQ : chartQ Pr A T0 (expCover a w) = Am⁻¹ * κ[G'] * (Amᴴ)⁻¹ := by
    rw [hcomp]
    rfl
  have hAQ : Am * (Am⁻¹ * κ[G'] * (Amᴴ)⁻¹) * Amᴴ = κ[G'] := by
    calc Am * (Am⁻¹ * κ[G'] * (Amᴴ)⁻¹) * Amᴴ = (Am * Am⁻¹) * κ[G'] * ((Amᴴ)⁻¹ * Amᴴ) := by
          simp only [mul_assoc]
      _ = κ[G'] := by
          rw [Matrix.mul_nonsing_inv _ hunit', Matrix.nonsing_inv_mul _ hunitH, one_mul, mul_one]
  have hRYv : ∀ v : Fin g → ℂ, κ[R] *ᵥ (κ[Y] *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← kappa_mul, hRY, kappa_one, Matrix.one_mulVec]
  have hYRv : ∀ v : Fin g → ℂ, κ[Y] *ᵥ (κ[R] *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← kappa_mul, hYR, kappa_one, Matrix.one_mulVec]
  have hback : ∀ v : Fin g → ℂ, Amᵀ *ᵥ ((Amᵀ)⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, Amᵀ *ᵥ y₁ = y := ⟨_, hback y⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = κ[Y] *ᵥ (κ[G'] *ᵥ y₁) := ⟨_, rfl⟩
  refine ⟨Amᵀ *ᵥ p₁, ?_, ?_, ?_⟩
  · have e : Amᵀ *ᵥ p₁ - y = Amᵀ *ᵥ (p₁ - y₁) := by rw [Matrix.mulVec_sub, hy₁]
    rw [e]
    refine span_mem hC hK hw _ ?_
    rw [Matrix.mulVec_sub, sub_eq_zero, hp₁, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← kappa_mul, ← kappa_mul, hPYG]
  · intro x hx
    obtain ⟨hv, hu⟩ := rad_coords hC x hx
    have hP : L.P w x = Amᵀ *ᵥ cst (uCo bas (x : Λ)) := by
      rw [hC.per w hw, hv, cst_zero, mulVec_zero, add_zero]
    have hPu := pr_kills hB hK _ hu
    have hc : cst (uCo bas (x : Λ)) = fun k => (((uCo bas (x : Λ) k : ℤ) : ℝ) : ℂ) := by
      funext k
      simp [cst]
    have hGu : κ[G'] *ᵥ cst (uCo bas (x : Λ)) = 0 := by
      rw [hc, kappa_mulVec_ofReal, compInv_kill Y hPu]
      funext k
      simp
    have hstar : star (cst (uCo bas (x : Λ))) = cst (uCo bas (x : Λ)) := by
      funext k
      simp [cst]
    rw [hP, conj_form, hstar, hGR, hp₁, dot_adj, dot_adj, kappa_transpose Y, hYT, hYRv,
      kappa_transpose, hG'T, hGu, dotProduct_zero]
  · intro y'
    obtain ⟨y'₁, hy'₁⟩ : ∃ y'₁, Amᵀ *ᵥ y'₁ = y' := ⟨_, hback y'⟩
    have h5 := conj_form Am Hm y'₁ p₁
    have h6 := conj_form Am (Am⁻¹ * κ[G'] * (Amᴴ)⁻¹) y'₁ y₁
    rw [hy'₁] at h5
    rw [hy'₁, hy₁, hAQ] at h6
    rw [h5, hQ, h6, hGR, hp₁, star_kappa_mulVec, star_kappa_mulVec, hRYv]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
