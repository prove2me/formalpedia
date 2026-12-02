-- Prove2me | solution 1 for DeGiorgi.bilinFormIntegrand_mul_smooth_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:59.855905+00:00
-- url     : https://prove2.me/submissions/4a9196ac-62c2-4836-9d1d-d98d8d3e68a2

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u w η : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hw : MemW1pWitness 2 w Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hp : (1 : ENNReal) ≤ 2) :
    ∀ x, bilinFormIntegrandOfCoeff A hu
        (hw.mul_smooth_bounded_p (d := d) hp hΩ hη hC₀ hC₁ hη_bound hη_grad_bound) x =
      η x * bilinFormIntegrandOfCoeff A hu hw x +
      w x * ⟪matMulE (A.a x) (hu.weakGrad x),
        (WithLp.toLp 2 fun i =>
          (fderiv ℝ η x) (EuclideanSpace.single i 1) : E)⟫_ℝ := by
  intro x
  -- The weakGrad of mul_smooth_bounded_p at x is:
  --   η x • hw.weakGrad x + toLp 2 (fun i => fderiv ℝ η x (single i 1) * w x)
  -- The bilinear-form integrand ⟪A∇u, ∇(η·w)⟫ distributes over this sum
  -- by bilinearity of the inner product.
  simp only [bilinFormIntegrandOfCoeff, MemW1pWitness.mul_smooth_bounded_p,
    inner_add_right, inner_smul_right]
  congr 1
  -- Factor w(x) out: ⟪v, toLp(f_i * c)⟫ = c * ⟪v, toLp(f_i)⟫
  -- The goal is: Σᵢ ⟪row_i, f_i * w⟫ = (Σᵢ ⟪row_i, f_i⟫) * w
  -- where ⟪a, b⟫_ℝ = a * b, so ⟪a, f_i * w⟫ = a * (f_i * w) = (a * f_i) * w = ⟪a, f_i⟫ * w
  simp only [PiLp.inner_apply, matMulE, Matrix.mulVec]
  rw [Finset.mul_sum]
  congr 1
  ext i
  -- ⟪a, b * c⟫_ℝ = c * ⟪a, b⟫_ℝ for reals
  rw [show (fderiv ℝ η x) (EuclideanSpace.single i 1) * w x =
      w x • ((fderiv ℝ η x) (EuclideanSpace.single i 1)) from by rw [smul_eq_mul]; ring,
    inner_smul_right]
end DeGiorgi
