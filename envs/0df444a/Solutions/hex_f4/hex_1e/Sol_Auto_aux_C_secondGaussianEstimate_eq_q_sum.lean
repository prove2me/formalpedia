-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_eq_q_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:51.391278+00:00
-- url     : https://prove2.me/submissions/14718895-d112-450a-82f2-8cdbc0a0ee19

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8e.hex_c6.Thm_Auto_aux_gaussianBumpEstimate_qpow_eq_rpow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_secondGaussianEstimate N = 8 * ∑ l ∈ Finset.range (N + 1),
      (Nat.choose N l : ℝ) * ((2 * Real.pi)⁻¹ : ℝ) ^ (N - l) *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by
  rw [C_secondGaussianEstimate]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hlN : l ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hsub : (l : ℝ) - N = -((N - l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlN]
    ring
  rw [hsub, ← aux_gaussianBumpEstimate_qpow_eq_rpow]
end Auto
