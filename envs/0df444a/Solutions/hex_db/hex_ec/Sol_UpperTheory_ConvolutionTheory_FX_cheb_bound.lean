-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.FX.cheb_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:41.003986+00:00
-- url     : https://prove2.me/submissions/f6a2ca61-6697-4e20-bbc3-932f6d736b7d

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
import Definitions.hex_dd.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
import Theorems.hex_b3.hex_4e.Thm_UpperTheory_ConvolutionTheory_FX_cheb_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx
open scoped ContDiff
namespace UpperTheory.ConvolutionTheory.FX
theorem _root_.solution :
    ∀ (η : ℝ) (m : ℕ), 0 < η → η ≤ 1 → (∀ a ∈ Set.Icc 0 η, |cheb η m a| ≤ 1) ∧ (∀ a ∈ Set.Icc (0 : ℝ) 1, |cheb η m a| ≤ (4 / η) ^ m) ∧ ∃ q : Polynomial ℝ, q.natDegree ≤ m ∧ ∀ a, q.eval a = cheb η m a := by
  intro η m hη hη1
  have hA : ∀ a ∈ Set.Icc 0 η, |cheb η m a| ≤ 1 := by
    intro a ha
    unfold cheb
    refine (UpperTheory.ConvolutionTheory.FX.cheb_facts m _).1 ?_
    have h0 : 0 ≤ 2 * a / η := div_nonneg (by linarith [ha.1]) hη.le
    have h2 : 2 * a / η ≤ 2 := by
      rw [div_le_iff₀ hη]; linarith [ha.2]
    rw [abs_le]; constructor <;> linarith
  refine ⟨hA, ?_, ?_⟩
  · intro a ha
    by_cases h : a ≤ η
    · refine (hA a ⟨ha.1, h⟩).trans (one_le_pow₀ ?_)
      rw [le_div_iff₀ hη]; linarith
    · have h : η < a := lt_of_not_ge h
      have h2 : 2 ≤ 2 * a / η := by
        rw [le_div_iff₀ hη]; linarith
      have h3 : 2 * (2 * a / η) ≤ 4 / η := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith [ha.2]) hη.le
      unfold cheb
      refine ((UpperTheory.ConvolutionTheory.FX.cheb_facts m _).2 (by linarith)).2.trans ?_
      exact pow_le_pow_left₀ (by linarith) (by linarith) m
  · refine ⟨(Polynomial.Chebyshev.T ℝ (m : ℤ)).comp
      (Polynomial.C (2 / η) * Polynomial.X + Polynomial.C (-1)), ?_, ?_⟩
    · refine Polynomial.natDegree_comp_le.trans ?_
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
      calc m * _ ≤ m * 1 := Nat.mul_le_mul_left m Polynomial.natDegree_linear_le
        _ = m := Nat.mul_one m
    · intro a
      unfold cheb
      rw [Polynomial.eval_comp]
      congr 1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
end UpperTheory.ConvolutionTheory.FX
