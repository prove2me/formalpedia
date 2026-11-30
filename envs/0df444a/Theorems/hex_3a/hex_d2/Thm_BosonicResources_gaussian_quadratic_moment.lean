-- Prove2me | Theorems.hex_3a.hex_d2.Thm_BosonicResources_gaussian_quadratic_moment
-- name    : BosonicResources.gaussian_quadratic_moment
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:43:57.153494+00:00
-- url     : https://prove2.me/theorems/3ad2bed4-2496-5668-b221-9ce366f0a2ca
-- title:
--   Second moments of a Gaussian with a positive definite quadratic form: $\int x_ax_c\,e^{-\frac12x^TAx}dx=\sqrt{(2\pi)^d/\det A}\,(A^{-1})_{ac}$
-- statement:
--   Let $\iota$ be a finite index set with $d$ elements, let $A$ be a real symmetric positive definite matrix on $\iota$, and let $a,c\in\iota$. Then the function $x\mapsto x_a x_c\exp\!\big(-\tfrac12x^{T}Ax\big)$ is integrable on $\mathbb R^{\iota}$ with respect to Lebesgue measure, and
--
--   $$
--   \int_{\mathbb R^{\iota}}x_a\,x_c\,\exp\!\Big(-\frac12\,x^{T}Ax\Big)\,dx\;=\;\sqrt{\frac{(2\pi)^{d}}{\det A}}\;\big(A^{-1}\big)_{ac}.
--   $$
--
--   This is the case of two factors of the moment (Wick, Isserlis) formula for Gaussian integrals: after division by the normalisation $\sqrt{(2\pi)^d/\det A}$ it says that the covariance matrix of the centred Gaussian distribution with precision matrix $A$ is $A^{-1}$. It is used to evaluate low Fock-space matrix elements of Gaussian quantum states from their characteristic functions.
--
--   **Formalization Note** The source gives the formula for $2N$ factors, $\int x_{k_1}\cdots x_{k_{2N}}\exp(-\tfrac12\sum A_{ij}x_ix_j)\,d^nx=\sqrt{(2\pi)^n/\det A}\,\frac{1}{2^NN!}\sum_{\sigma\in S_{2N}}(A^{-1})_{k_{\sigma(1)}k_{\sigma(2)}}\cdots(A^{-1})_{k_{\sigma(2N-1)}k_{\sigma(2N)}}$; for $N=1$ the sum over the two permutations is $2(A^{-1})_{k_1k_2}$ because $A^{-1}$ is symmetric. The quadratic form is `x ⬝ᵥ (A *ᵥ x)` and the integral is over `ι → ℝ` with its product Lebesgue measure.
-- source:
--   Gaussian integral, Wikipedia, https://en.wikipedia.org/wiki/Gaussian_integral#n-dimensional_and_functional_generalization, section "n-dimensional and functional generalization": ∫ x_{k_1}⋯x_{k_{2N}} exp(−½ Σ A_ij x_i x_j) dⁿx = sqrt((2π)ⁿ/det A) (1/(2^N N!)) Σ_{σ∈S_2N} (A⁻¹)_{k_σ(1)k_σ(2)}⋯(A⁻¹)_{k_σ(2N−1)k_σ(2N)}, case N = 1

import Mathlib

open MeasureTheory
open scoped Matrix

namespace BosonicResources

/-- **Second moments of a centred Gaussian function with a general positive definite quadratic form.**
For a finite index set `ι`, a real symmetric positive definite matrix `A` on `ι` and indices `a, c ∈ ι`,

`∫_{ℝ^ι} x_a x_c exp(−½ xᵀAx) dx = √((2π)^{|ι|} / det A) · (A⁻¹)_{ac}`,

and the integrand is integrable.

**Formalization Note.** `dx` is Lebesgue measure on `ι → ℝ`. -/
theorem gaussian_quadratic_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (a c : ι) :
    Integrable (fun x : ι → ℝ => x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) ∧
    ∫ x : ι → ℝ, x a * x c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) * A⁻¹ a c := by sorry

end BosonicResources
