-- Prove2me | solution 1 for PaleyWeil.abs_splitLPrimeSum_lt_weak_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:56:26.426434+00:00
-- url     : https://prove2.me/submissions/eca6ad6f-d059-487f-80fb-49d592afd41e

import Theorems.hex_ec.hex_81.Thm_PaleyWeil_splitLPrimeSum_eq_extension_sum
import Theorems.hex_e5.hex_53.Thm_PaleyWeil_abs_split_extension_sum_lt_weak_bound
import Mathlib
import Definitions.hex_85.hex_96.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitLSeriesDefs
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil
namespace Polynomial
end Polynomial


open Polynomial Finset
open PaleyWeil


theorem _root_.solution {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : ringChar K ≠ 2) (s : Finset K) (hs3 : 3 ≤ s.card)
    (hq : 6 * s.card < Fintype.card K) (n : ℕ) (hn : 0 < n) :
    |(splitLPrimeSum s n : ℝ)| <
      (5 * (s.card : ℝ)) * (Real.sqrt (Fintype.card K)) ^ n  := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpf : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let L := FiniteField.Extension K p n
  letI : Fintype L := Fintype.ofFinite L
  letI : DecidableEq L := Classical.decEq L
  have hLchar : ringChar L ≠ 2 := by rw [← Algebra.ringChar_eq K L]; exact hK
  have hrank : Module.finrank K L = n := FiniteField.finrank_extension K p n
  have hcard : Fintype.card L = Fintype.card K ^ n := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have heq := PaleyWeil.splitLPrimeSum_eq_extension_sum (L := L) hK hLchar s
  rw [hrank] at heq
  have hlt : 6 * s.card < Fintype.card L := by
    rw [hcard]
    have : Fintype.card K ≤ Fintype.card K ^ n := Nat.le_self_pow (by omega) _
    omega
  have B := PaleyWeil.abs_split_extension_sum_lt_weak_bound (K := K) (L := L) hLchar s hs3 hlt
  rw [← heq] at B
  have hsqrt : Real.sqrt (Fintype.card L : ℝ) = (Real.sqrt (Fintype.card K)) ^ n := by
    rw [hcard]; push_cast
    rw [eq_comm, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsqrt] at B
  exact B


