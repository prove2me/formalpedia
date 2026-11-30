-- Prove2me | solution 1 for Auto.exists_real_even_schwartz_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:46:48.31357+00:00
-- url     : https://prove2.me/submissions/08f6f978-921a-4f67-af78-5b500b5480a2

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_aa.hex_03.Thm_Auto_aux_fourier_re_fourierInv_of_real_even
public import Theorems.hex_9b.hex_a1.Thm_Auto_aux_fourierInv_even_of_even

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution
    (H : ℝ → ℂ) (hcompact : HasCompactSupport H)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H)
    (hreal : ∀ x : ℝ, ∃ r : ℝ, H x = r)
    (heven : ∀ x : ℝ, H (-x) = H x) :
    ∃ phi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ, FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) xi = H xi) ∧
      ∀ x : ℝ, phi (-x) = phi x := by
  let HC : SchwartzMap ℝ ℂ := hcompact.toSchwartzMap hsmooth
  let G : SchwartzMap ℝ ℂ := FourierTransformInv.fourierInv HC
  let phi : SchwartzMap ℝ ℝ := G.postcompCLM (𝕜 := ℝ) Complex.reCLM
  refine ⟨phi, ?_, ?_⟩
  · intro xi
    have hHC : (HC : ℝ → ℂ) = H := by
      funext x
      rfl
    have hG : (G : ℝ → ℂ) = FourierTransformInv.fourierInv H := by
      change (FourierTransformInv.fourierInv HC : ℝ → ℂ) = _
      rw [SchwartzMap.fourierInv_coe, hHC]
    change FourierTransform.fourier (fun x : ℝ => ((G x).re : ℂ)) xi = H xi
    rw [hG]
    apply aux_fourier_re_fourierInv_of_real_even
    · exact hsmooth.continuous
    · exact hsmooth.continuous.integrable_of_hasCompactSupport hcompact
    · rw [← hG]
      exact G.integrable
    · exact hreal
    · exact heven
  · intro x
    have hHC : (HC : ℝ → ℂ) = H := by
      funext y
      rfl
    have hG : (G : ℝ → ℂ) = FourierTransformInv.fourierInv H := by
      change (FourierTransformInv.fourierInv HC : ℝ → ℂ) = _
      rw [SchwartzMap.fourierInv_coe, hHC]
    change (G (-x)).re = (G x).re
    rw [hG]
    exact congrArg Complex.re (aux_fourierInv_even_of_even H heven x)
end Auto
