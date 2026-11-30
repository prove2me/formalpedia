-- Prove2me | solution 1 for Auto.aux_secondGaussian_leibniz_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:53.356272+00:00
-- url     : https://prove2.me/submissions/9a80bc34-3475-44e4-9997-61c6a020dbd1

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
theorem _root_.solution (N : ℕ) (Q S : ℝ → ℂ) (x T : ℝ)
    (A B : ℕ → ℝ) (hQcont : ContDiffAt ℝ N Q x)
    (hScont : ContDiffAt ℝ N S x) (_hT : 0 ≤ T)
    (hA : ∀ l : ℕ, l ≤ N → 0 ≤ A l)
    (hB : ∀ l : ℕ, l ≤ N → 0 ≤ B l)
    (hQ : ∀ l : ℕ, l ≤ N → ‖iteratedDeriv l Q x‖ ≤ A l)
    (hS : ∀ l : ℕ, l ≤ N → ‖iteratedDeriv l S x‖ ≤ B l * T) :
    ‖iteratedDeriv N (Q * S) x‖ ≤
      ∑ l ∈ Finset.range (N + 1), (Nat.choose N l : ℝ) * A l * B (N - l) * T := by
  rw [iteratedDeriv_mul hQcont hScont]
  calc
    ‖∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) * iteratedDeriv i Q x *
        iteratedDeriv (N - i) S x‖ ≤
        ∑ i ∈ Finset.range (N + 1), ‖(N.choose i : ℂ) * iteratedDeriv i Q x *
          iteratedDeriv (N - i) S x‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          ‖iteratedDeriv i Q x‖ * ‖iteratedDeriv (N - i) S x‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * A i * B (N - i) * T := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsub : N - i ≤ N := Nat.sub_le _ _
      have hcoeff : 0 ≤ (N.choose i : ℝ) := by positivity
      have hBi : 0 ≤ B (N - i) := hB _ hsub
      have hAi : 0 ≤ A i := hA _ hiN
      calc
        (N.choose i : ℝ) * ‖iteratedDeriv i Q x‖ * ‖iteratedDeriv (N - i) S x‖ ≤
            (N.choose i : ℝ) * A i * (B (N - i) * T) := by
          gcongr
          · exact hQ i hiN
          · exact hS (N - i) hsub
        _ = (N.choose i : ℝ) * A i * B (N - i) * T := by ring
end Auto
