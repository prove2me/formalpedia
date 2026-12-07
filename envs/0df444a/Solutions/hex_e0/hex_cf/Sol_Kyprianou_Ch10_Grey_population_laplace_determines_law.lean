-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_laplace_determines_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:15:57.360386+00:00
-- url     : https://prove2.me/submissions/6f3f7d5a-add9-4e4a-a501-b212305f9161

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_ae.hex_1a.Thm_Kyprianou_Ch10_Grey_compact_probability_moments_unique
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem solution (P Q : ProbabilityMeasure Mass)
    (h : ∀ n : ℕ, n ≠ 0 →
      (∫⁻ z, expNegMass (n : Time) z ∂(P : Measure Mass)) =
        ∫⁻ z, expNegMass (n : Time) z ∂(Q : Measure Mass)) : P = Q := by
  let g : C(Mass,ℝ) := ⟨fun z => (expNegMass 1 z).toReal,
    (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).2⟩
  have hgval (z : Mass) (hz : z ≠ ⊤) : g z = Real.exp (-z.toReal) := by
    simp [g,expNegMass,hz,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hgTop : g ⊤ = 0 := by simp [g,expNegMass]
  have hg : Function.Injective g := by
    intro z w he
    by_cases hz : z = ⊤
    · subst z
      by_contra hw
      rw [hgTop,hgval w (Ne.symm hw)] at he
      exact (Real.exp_pos _).ne' he.symm
    by_cases hw : w = ⊤
    · subst w
      rw [hgTop,hgval z hz] at he
      exact False.elim ((Real.exp_pos _).ne' he)
    rw [hgval z hz,hgval w hw] at he
    exact (ENNReal.toReal_eq_toReal_iff' hz hw).mp (neg_injective (Real.exp_injective he))
  apply Kyprianou.Ch10.Grey.compact_probability_moments_unique g hg
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  have hnp : 0 < (n : Time) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hPow (z : Mass) : g z ^ n = (expNegMass (n : Time) z).toReal := by
    by_cases hz : z = ⊤
    · subst z; simp [hgTop,expNegMass,hn]
    · rw [hgval z hz,← Real.exp_nat_mul]
      simp [expNegMass,hz,ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm, neg_mul]
  have hF (S : ProbabilityMeasure Mass) :
      (∫ z, (expNegMass (n : Time) z).toReal ∂(S : Measure Mass)) =
        (∫⁻ z, expNegMass (n : Time) z ∂(S : Measure Mass)).toReal := by
    apply integral_toReal (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous _ hnp).1.measurable.aemeasurable
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z = ⊤ <;> simp [expNegMass, hz, ENNReal.ofReal_lt_top]
  simp_rw [hPow]
  rw [hF P, hF Q, h n hn]
