-- Prove2me | solution 1 for PaleyWeil.sum_paleyElementaryMoment_interval
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:11:19.694228+00:00
-- url     : https://prove2.me/submissions/7d9f100b-2503-408d-a991-9e964c433193

import Theorems.hex_10.hex_da.Thm_PaleyWeil_abs_splitCharacterSum_le
import Theorems.hex_ea.hex_06.Thm_PaleyWeil_abs_splitCharacterSum_add_one_le
import Definitions.hex_7c.hex_76.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitEvenReduction
import Definitions.hex_7e.hex_00.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659Histogram
import Definitions.hex_f3.hex_e1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659LowMoments
import Definitions.hex_12.hex_a6.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659MomentTotals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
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
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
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
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil


open Finset
open PaleyWeil


set_option maxRecDepth 100000 in
theorem _root_.solution (H : Finset PaleyField) (j : ℕ)
    (hj3 : 3 ≤ j) (hj33 : j ≤ 33) :
    (Nat.choose H.card j : ℤ) * (paleyCharacterCenter j - paleyCharacterRadius j) ≤
        (∑ x : PaleyField, paleyElementaryMoment H j x) ∧
      (∑ x : PaleyField, paleyElementaryMoment H j x) ≤
        (Nat.choose H.card j : ℤ) * (paleyCharacterCenter j + paleyCharacterRadius j)  := by
  classical
  have hq : Fintype.card PaleyWeil.PaleyField = 2659 := ZMod.card 2659
  have hchar : ringChar PaleyWeil.PaleyField ≠ 2 := by
    rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
  have hswap : (∑ x : PaleyWeil.PaleyField, PaleyWeil.paleyElementaryMoment H j x)
      = ∑ A ∈ H.powersetCard j, PaleyWeil.splitCharacterSum A := by
    unfold PaleyWeil.paleyElementaryMoment PaleyWeil.splitCharacterSum PaleyWeil.paleySign
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun x _ => ?_))
    rw [map_prod]
  have hsqrt : Real.sqrt (2659:ℝ) < 51.5656 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have key : ∀ A ∈ H.powersetCard j,
      PaleyWeil.paleyCharacterCenter j - PaleyWeil.paleyCharacterRadius j ≤ PaleyWeil.splitCharacterSum A ∧
      PaleyWeil.splitCharacterSum A ≤ PaleyWeil.paleyCharacterCenter j + PaleyWeil.paleyCharacterRadius j := by
    intro A hA
    have hAc : A.card = j := (Finset.mem_powersetCard.1 hA).2
    suffices h : |PaleyWeil.splitCharacterSum A - PaleyWeil.paleyCharacterCenter j| ≤ PaleyWeil.paleyCharacterRadius j by
      rw [abs_le] at h; omega
    have fin : ∀ (z : ℤ) (k : ℕ), k ≤ 16 → |(z:ℝ)| ≤ (2*k : ℕ) * Real.sqrt (2659:ℝ) →
        |z| ≤ ((103132 * k / 1000 : ℕ) : ℤ) := by
      intro z k hk h
      have h2 : |(z:ℝ)| * 1000 < 103132 * k + 1 := by
        have : ((2*k : ℕ):ℝ) * Real.sqrt (2659:ℝ) ≤ ((2*k : ℕ):ℝ) * 51.5656 :=
          mul_le_mul_of_nonneg_left hsqrt.le (by positivity)
        have := h.trans this
        push_cast at this
        have : (0:ℝ) ≤ k := by positivity
        nlinarith
      have h3 : |z| * 1000 < 103132 * k + 1 := by exact_mod_cast h2
      have : (103132 * (k:ℤ)) % 1000 < 1000 := Int.emod_lt_of_pos _ (by norm_num)
      interval_cases k <;> omega
    rcases Nat.even_or_odd j with he | ho
    · have h2 : j % 2 = 0 := Nat.even_iff.1 he
      have h4 : 4 ≤ j := by omega
      have B := PaleyWeil.abs_splitCharacterSum_add_one_le (K := PaleyWeil.PaleyField) hchar A (by omega)
        (by rw [hq]; omega) (hAc ▸ he)
      rw [hq, hAc] at B
      have e1 : PaleyWeil.paleyCharacterCenter j = -1 := by simp [PaleyWeil.paleyCharacterCenter, h2]
      have e2 : PaleyWeil.paleyCharacterRadius j = ((103132 * ((j-2)/2) / 1000 : ℕ) : ℤ) := by
        simp [PaleyWeil.paleyCharacterRadius, PaleyWeil.paleyCharacterRadiusNat, h2]
      rw [e1, e2, sub_neg_eq_add]
      refine fin _ _ (by omega) ?_
      rw [show 2 * ((j-2)/2) = j - 2 by omega]
      push_cast at B ⊢
      exact B
    · have h2 : j % 2 = 1 := Nat.odd_iff.1 ho
      have B := PaleyWeil.abs_splitCharacterSum_le (K := PaleyWeil.PaleyField) hchar A (by omega) (by rw [hq]; omega)
      rw [hq, hAc] at B
      have e1 : PaleyWeil.paleyCharacterCenter j = 0 := by simp [PaleyWeil.paleyCharacterCenter, h2]
      have e2 : PaleyWeil.paleyCharacterRadius j = ((103132 * ((j-1)/2) / 1000 : ℕ) : ℤ) := by
        simp [PaleyWeil.paleyCharacterRadius, PaleyWeil.paleyCharacterRadiusNat, h2]
      rw [e1, e2, sub_zero]
      refine fin _ _ (by omega) ?_
      rw [show 2 * ((j-1)/2) = j - 1 by omega]
      exact_mod_cast B
  rw [hswap]
  constructor
  · have := Finset.card_nsmul_le_sum (H.powersetCard j) PaleyWeil.splitCharacterSum _ (fun A hA => (key A hA).1)
    simpa [Finset.card_powersetCard, nsmul_eq_mul] using this
  · have := Finset.sum_le_card_nsmul (H.powersetCard j) PaleyWeil.splitCharacterSum _ (fun A hA => (key A hA).2)
    simpa [Finset.card_powersetCard, nsmul_eq_mul] using this


