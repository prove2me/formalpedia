-- Prove2me | solution 1 for Auto.aux_fourier_tensor_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:04.878403+00:00
-- url     : https://prove2.me/submissions/75452ef1-abce-4e4a-ab75-1844fe097c35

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
theorem _root_.solution (f g : ℝ → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) =>
      (f (u 0) * g (u 1) : ℂ)) xi =
    FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) := by
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let F : Fin 2 → ℝ → ℂ := fun i x =>
    if i = 0 then
      Complex.exp (↑(-2 * Real.pi * x * xi 0) * Complex.I) * (f x : ℂ)
    else Complex.exp (↑(-2 * Real.pi * x * xi 1) * Complex.I) * (g x : ℂ)
  calc
    (∫ x : Fin 2 → ℝ,
      Complex.exp (↑(-2 * Real.pi * ⟪WithLp.toLp 2 x, xi⟫) * Complex.I) •
        ((f ((WithLp.toLp 2 x) 0) : ℂ) * (g ((WithLp.toLp 2 x) 1) : ℂ))) =
      ∫ x : Fin 2 → ℝ, ∏ i, F i (x i) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F]
        rw [Fin.prod_univ_two]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, neg_mul,
          Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        have hphase :
            Complex.exp (-(2 * (Real.pi : ℂ) *
              ((xi 0 : ℂ) * (x 0 : ℂ) + (xi 1 : ℂ) * (x 1 : ℂ)) * Complex.I)) =
              Complex.exp (-(2 * (Real.pi : ℂ) * (x 0 : ℂ) * (xi 0 : ℂ) * Complex.I)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * (x 1 : ℂ) * (xi 1 : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hphase]
        ring
    _ = (∫ x, F 0 x) * ∫ x, F 1 x := by
      rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
      simp only [Fin.prod_univ_two]
    _ = _ := by
      dsimp [F]
      simp only [neg_mul, Fin.isValue, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Real.ringHom_apply]
      apply congrArg₂ (· * ·)
      · apply integral_congr_ae
        filter_upwards [] with x
        ring_nf
      · apply integral_congr_ae
        filter_upwards [] with x
        ring_nf
end Auto
