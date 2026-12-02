-- Prove2me | solution 1 for DeGiorgi.weighted_caccioppoli_absorb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:30:12.096625+00:00
-- url     : https://prove2.me/submissions/322c0ef2-2617-430d-b52c-f541dcad17a4

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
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
private lemma weighted_caccioppoli_pointwise
    {Λ η ζ E M v : ℝ}
    (hΛ : 0 < Λ)
    (hcoeff : |M| ^ 2 ≤ Λ * E) :
    2 * η * |v| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * E + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
  let s := Real.sqrt (2 * Λ)
  have hs_pos : 0 < s := by
    dsimp [s]
    apply Real.sqrt_pos.2
    positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * Λ := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hyoung :
      2 * (η * |M| / s) * (s * ζ * |v|) ≤
        (η * |M| / s) ^ 2 + (s * ζ * |v|) ^ 2 := by
    nlinarith [sq_nonneg ((η * |M| / s) - (s * ζ * |v|))]
  have hcoeff' : η ^ 2 * |M| ^ 2 / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * E := by
    have hmul :
        (η ^ 2 / (2 * Λ)) * (|M| ^ 2) ≤ (η ^ 2 / (2 * Λ)) * (Λ * E) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac : (η ^ 2 / (2 * Λ)) * (Λ * E) = (1 / 2 : ℝ) * η ^ 2 * E := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |v| * ζ * |M| ≤ η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    have hconv :
        2 * (η * |M| / s) * (s * ζ * |v|) =
          2 * η * |v| * ζ * |M| := by
      field_simp [hs_ne]
    have hsq1 :
        (η * |M| / s) ^ 2 = η ^ 2 * |M| ^ 2 / (2 * Λ) := by
      rw [div_pow, hs_sq]
      field_simp [hΛ.ne']
    have hsq2 :
        (s * ζ * |v|) ^ 2 = 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq]
    rwa [hconv, hsq1, hsq2] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 ≤
        (1 / 2 : ℝ) * η ^ 2 * E + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    nlinarith [hcoeff']
  exact hmain.trans hsum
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
    {E M η ζ v : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * E x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * E x)
    (hleft_int : Integrable (fun x => η x ^ 2 * E x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |v x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * |v x| ^ 2) μ) :
    ∫ x, η x ^ 2 * E x ∂μ ≤ 4 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
  have hupper_pt :
      ∀ᵐ x ∂μ,
        2 * η x * |v x| * ζ x * |M x| ≤
          (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 := by
    filter_upwards [hcoeff] with x hx
    exact weighted_caccioppoli_pointwise hΛ hx
  have hupper_int :
      Integrable (fun x => (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) μ := by
    exact ((hleft_int.const_mul (1 / 2 : ℝ)).add (hbound_int.const_mul (2 * Λ))).congr
      (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
  have hcross_bound :
      ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ ≤
        ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hcross_int hupper_int ?_
    exact hupper_pt
  have hsplit :
      ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ =
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    have hrewrite :
        (fun x => (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) =
          (fun x => ((1 / 2 : ℝ) * (η x ^ 2 * E x)) + ((2 * Λ) * (ζ x ^ 2 * |v x| ^ 2))) := by
      funext x
      ring
    rw [hrewrite, integral_add (hleft_int.const_mul (1 / 2 : ℝ)) (hbound_int.const_mul (2 * Λ))]
    rw [integral_const_mul, integral_const_mul]
  have hmain :
      ∫ x, η x ^ 2 * E x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    calc
      ∫ x, η x ^ 2 * E x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ := hcore
      _ ≤ ∫ x, (1 / 2 : ℝ) * η x ^ 2 * E x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := hcross_bound
      _ = (1 / 2 : ℝ) * ∫ x, η x ^ 2 * E x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := hsplit
  linarith
end DeGiorgi
