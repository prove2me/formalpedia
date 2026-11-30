-- Prove2me | solution 1 for Auto.aux_diagonalSquareRootFrequency_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:59.786846+00:00
-- url     : https://prove2.me/submissions/2b917a06-d4b5-4835-bfba-c74d3e51f750

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (ξ : ℝ) :
    0 ≤ Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ) := by
  have ht₀ : 0 ≤ t₀ := by linarith
  have ht₀₁ : t₀ ≤ t₁ := by linarith
  have hsquares : (t₀ * ξ) ^ 2 ≤ (t₁ * ξ) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht₀ ht₀₁ 2) (sq_nonneg ξ)
  have hexp : Auto.gaussian (t₁ * ξ) ≤ Auto.gaussian (t₀ * ξ) := by
    change Real.exp (-Real.pi * (t₁ * ξ) ^ 2) ≤
      Real.exp (-Real.pi * (t₀ * ξ) ^ 2)
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, hsquares]
  linarith
end Auto
