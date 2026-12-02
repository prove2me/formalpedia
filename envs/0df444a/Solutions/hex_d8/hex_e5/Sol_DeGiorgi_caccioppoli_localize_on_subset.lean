-- Prove2me | solution 1 for DeGiorgi.caccioppoli_localize_on_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:30:16.665037+00:00
-- url     : https://prove2.me/submissions/c28d648f-6a5d-497d-84b9-1818e733f5d4

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section WeightedPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_const_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (c : ℝ) (x : E) :
    (hu.sub_const hΩ c).weakGrad x = hu.weakGrad x := rfl
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_weakGrad
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω)
    (x : E) :
    (hu.sub hv).weakGrad x = hu.weakGrad x - hv.weakGrad x := rfl
end WeightedPDE
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t)
    {G v η ζ : α → ℝ} {C_coeff C_grad : ℝ}
    (hs_meas : MeasurableSet s) (ht_meas : MeasurableSet t)
    (hη_eq_one : ∀ x ∈ s, η x = 1)
    (hC_coeff : 0 ≤ C_coeff) (hC_grad : 0 ≤ C_grad)
    (hζ_nonneg : ∀ x ∈ t, 0 ≤ ζ x)
    (hζ_bound : ∀ x ∈ t, ζ x ≤ C_grad)
    (h_weighted :
      ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ ≤
        C_coeff * ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ)
    (hweighted_int : IntegrableOn (fun x => η x ^ 2 * ‖G x‖ ^ 2) t μ)
    (hzv_int : IntegrableOn (fun x => ζ x ^ 2 * |v x| ^ 2) t μ)
    (hv_sq_int : IntegrableOn (fun x => |v x| ^ 2) t μ) :
    ∫ x in s, ‖G x‖ ^ 2 ∂μ ≤
      C_coeff * C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
  have hleft_eq :
      ∫ x in s, ‖G x‖ ^ 2 ∂μ = ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' (μ := μ) ?_).2 ?_
    · exact hs_meas
    · filter_upwards with x hx
      simp [hη_eq_one x hx]
  have hweighted_nonneg : ∀ x, 0 ≤ η x ^ 2 * ‖G x‖ ^ 2 := by
    intro x
    positivity
  have hleft_mono :
      ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ ≤ ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := by
    exact setIntegral_mono_set hweighted_int
      (ae_of_all _ hweighted_nonneg) (ae_of_all _ hst)
  have hgrad_pt :
      ∀ x ∈ t, ζ x ^ 2 * |v x| ^ 2 ≤ C_grad ^ 2 * |v x| ^ 2 := by
    intro x hx
    have hsq : ζ x ^ 2 ≤ C_grad ^ 2 := by
      nlinarith [hζ_nonneg x hx, hζ_bound x hx, hC_grad]
    apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hsq
  have hgrad_int :
      IntegrableOn (fun x => C_grad ^ 2 * |v x| ^ 2) t μ := by
    exact hv_sq_int.const_mul (C_grad ^ 2)
  have hgrad_bound :
      ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ ≤ ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hzv_int hgrad_int ?_
    refine (ae_restrict_iff' (μ := μ) ?_).2 ?_
    · exact ht_meas
    · filter_upwards with x hx
      exact hgrad_pt x hx
  have hconst_mul :
      ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ =
        C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
    rw [integral_const_mul]
  calc
    ∫ x in s, ‖G x‖ ^ 2 ∂μ = ∫ x in s, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := hleft_eq
    _ ≤ ∫ x in t, η x ^ 2 * ‖G x‖ ^ 2 ∂μ := hleft_mono
    _ ≤ C_coeff * ∫ x in t, ζ x ^ 2 * |v x| ^ 2 ∂μ := h_weighted
    _ ≤ C_coeff * ∫ x in t, C_grad ^ 2 * |v x| ^ 2 ∂μ := by
      gcongr
    _ = C_coeff * C_grad ^ 2 * ∫ x in t, |v x| ^ 2 ∂μ := by
      rw [hconst_mul]
      ring
end DeGiorgi
