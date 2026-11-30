-- Prove2me | solution 1 for PaleyWeil.abs_splitCharacterSum_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:04:08.352129+00:00
-- url     : https://prove2.me/submissions/aa1643c0-f4a6-4487-a10e-ec6c05992a6b

import Theorems.hex_10.hex_da.Thm_PaleyWeil_abs_splitCharacterSum_le
import Theorems.hex_ce.hex_ee.Thm_PaleyWeil_splitCharacterSum_even_reduction
import Definitions.hex_7c.hex_76.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitEvenReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil
namespace Polynomial
end Polynomial


/-!
Sharp Weil bounds for products of distinct linear factors. The proof combines
the exact unique-factorization recurrence with the verified weak Stepanov
estimate in every finite extension and complex power-sum amplification.
-/
open Polynomial Finset
open scoped PowerSeries
open PaleyWeil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]


theorem _root_.solution (hK : ringChar K ≠ 2) (s : Finset K)
    (hs4 : 4 ≤ s.card) (hq : 6 * s.card < Fintype.card K) (heven : Even s.card) :
    |(splitCharacterSum s : ℝ) + 1| ≤
      ((s.card - 2 : ℕ) : ℝ) * Real.sqrt (Fintype.card K)  := by
  classical
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have hc : (PaleyWeil.reciprocalRoots s a).card = s.card - 1 := by
    unfold PaleyWeil.reciprocalRoots
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem ha]
    intro x _ y _ h
    exact sub_left_injective (inv_injective h)
  have h := PaleyWeil.abs_splitCharacterSum_le hK (PaleyWeil.reciprocalRoots s a) (by omega) (by omega)
  rw [hc, show s.card - 1 - 1 = s.card - 2 by omega] at h
  have e := PaleyWeil.splitCharacterSum_even_reduction s a ha heven
  have e' : (PaleyWeil.splitCharacterSum s : ℝ) + 1 =
      ((quadraticChar K (PaleyWeil.reciprocalScale s a) : ℤ) : ℝ) *
        (PaleyWeil.splitCharacterSum (PaleyWeil.reciprocalRoots s a) : ℝ) := by exact_mod_cast e
  have h1 : |((quadraticChar K (PaleyWeil.reciprocalScale s a) : ℤ) : ℝ)| ≤ 1 := by
    have : |quadraticChar K (PaleyWeil.reciprocalScale s a)| ≤ 1 := by
      by_cases hy : PaleyWeil.reciprocalScale s a = 0
      · simp [hy]
      · rcases quadraticChar_dichotomy hy with h | h <;> simp [h]
    exact_mod_cast this
  rw [e', abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h


