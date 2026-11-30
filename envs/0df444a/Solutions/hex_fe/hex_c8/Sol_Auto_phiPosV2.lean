-- Prove2me | solution 1 for Auto.phiPosV2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:04:17.290138+00:00
-- url     : https://prove2.me/submissions/2c429862-4c8b-4ce3-b900-862a8b212e25

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2), Psi u = Psi (aux_swapTwo u))
    (hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2), g (u 0) * g (u 1) * Psi u)
    (xi : ℝ) :
    0 ≤ (FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Psi u : ℂ))
      (WithLp.toLp 2 ![xi, -xi])).re := by
  have _hsym := hsym
  have hinter (u : EuclideanSpace ℝ (Fin 2)) :
      inner ℝ u (WithLp.toLp 2 ![xi, -xi]) = xi * (u 0 - u 1) := by
    change inner ℝ (WithLp.toLp 2 u.ofLp) (WithLp.toLp 2 ![xi, -xi]) = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  let c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * xi * x)
  let s : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * xi * x)
  have hcbounded : aux_bounded c := by
    constructor
    · dsimp [c]
      fun_prop
    · apply (Metric.isBounded_Icc (-1) 1).subset
      rintro _ ⟨x, rfl⟩
      exact abs_le.mp (Real.abs_cos_le_one _)
  have hsbounded : aux_bounded s := by
    constructor
    · dsimp [s]
      fun_prop
    · apply (Metric.isBounded_Icc (-1) 1).subset
      rintro _ ⟨x, rfl⟩
      exact abs_le.mp (Real.abs_sin_le_one _)
  have hcpos := hpos c hcbounded
  have hspos := hpos s hsbounded
  by_cases hPsi : Integrable Psi
  · have hPsiC : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => (Psi u : ℂ)) := hPsi.ofReal
    have hphase : Integrable (fun u : EuclideanSpace ℝ (Fin 2) =>
        𝐞 (-inner ℝ u (WithLp.toLp 2 ![xi, -xi])) • (Psi u : ℂ)) := by
      rw [Real.fourierIntegral_convergent_iff]
      exact hPsiC
    have hcint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => c (u 0) * c (u 1) * Psi u) := by
      apply hPsi.bdd_mul
      · fun_prop
      · filter_upwards [] with u
        change |c (u 0) * c (u 1)| ≤ 1
        rw [abs_mul]
        simpa [c] using mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _)
          (Real.abs_cos_le_one _)
    have hsint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) => s (u 0) * s (u 1) * Psi u) := by
      apply hPsi.bdd_mul
      · fun_prop
      · filter_upwards [] with u
        change |s (u 0) * s (u 1)| ≤ 1
        rw [abs_mul]
        simpa [s] using mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
          (Real.abs_sin_le_one _)
    rw [Real.fourier_eq]
    change 0 ≤ RCLike.re (∫ u : EuclideanSpace ℝ (Fin 2),
      𝐞 (-inner ℝ u (WithLp.toLp 2 ![xi, -xi])) • (Psi u : ℂ))
    rw [← integral_re hphase]
    calc
      0 ≤ (∫ u : EuclideanSpace ℝ (Fin 2), c (u 0) * c (u 1) * Psi u) +
          ∫ u : EuclideanSpace ℝ (Fin 2), s (u 0) * s (u 1) * Psi u :=
        add_nonneg hcpos hspos
      _ = ∫ u : EuclideanSpace ℝ (Fin 2),
          c (u 0) * c (u 1) * Psi u + s (u 0) * s (u 1) * Psi u := by
        rw [integral_add hcint hsint]
      _ = ∫ u : EuclideanSpace ℝ (Fin 2),
          RCLike.re (𝐞 (-inner ℝ u (WithLp.toLp 2 ![xi, -xi])) • (Psi u : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with u
        have hcos : Real.cos (2 * Real.pi * (-inner ℝ u (WithLp.toLp 2 ![xi, -xi]))) =
            c (u 0) * c (u 1) + s (u 0) * s (u 1) := by
          rw [hinter]
          rw [show 2 * Real.pi * (-(xi * (u 0 - u 1))) =
              -(2 * Real.pi * xi * u 0 - 2 * Real.pi * xi * u 1) by ring,
            Real.cos_neg, Real.cos_sub]
        rw [Circle.smul_def, Real.fourierChar_apply]
        simp only [smul_eq_mul, RCLike.mul_re]
        change c (u 0) * c (u 1) * Psi u + s (u 0) * s (u 1) * Psi u =
          (Complex.exp ((↑(2 * Real.pi * (-inner ℝ u (WithLp.toLp 2 ![xi, -xi]))) : ℂ) *
            Complex.I)).re * Psi u -
          (Complex.exp ((↑(2 * Real.pi * (-inner ℝ u (WithLp.toLp 2 ![xi, -xi]))) : ℂ) *
            Complex.I)).im * 0
        rw [Complex.exp_ofReal_mul_I_re, mul_zero, sub_zero, hcos]
        ring
  · have hPsiC : ¬ Integrable (fun u : EuclideanSpace ℝ (Fin 2) => (Psi u : ℂ)) := by
      intro h
      apply hPsi
      simpa using h.re
    have hphase : ¬ Integrable (fun u : EuclideanSpace ℝ (Fin 2) =>
        𝐞 (-inner ℝ u (WithLp.toLp 2 ![xi, -xi])) • (Psi u : ℂ)) := by
      rw [Real.fourierIntegral_convergent_iff]
      exact hPsiC
    rw [Real.fourier_eq, integral_undef hphase]
    norm_num
end Auto
