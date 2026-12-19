-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.threeEntropy_variance_dominated_by_two_values
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:15.176277+00:00
-- url     : https://prove2.me/submissions/cf776734-1480-4d51-849e-d86f6405b9ee

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private noncomputable def logMoment (x : ℝ) : ℝ := x * Real.log x ^ 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private noncomputable def momentVariance (r : Fin 3 → ℝ) : ℝ :=
  (∑ i, logMoment (r i)) - threeEntropy r ^ 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem logMoment_continuousOn : ContinuousOn logMoment (Ici (0 : ℝ)) := by
  intro x hx
  change 0 ≤ x at hx
  rcases lt_or_eq_of_le hx with hx | hx
  · exact (continuousAt_id.mul ((continuousAt_id.log hx.ne').pow 2)).continuousWithinAt
  · subst x
    have hGT : ContinuousWithinAt logMoment (Ioi (0 : ℝ)) 0 := by
      have hl := (tendsto_log_mul_rpow_nhdsGT_zero
        (by norm_num : (0 : ℝ) < 1 / 2)).pow 2
      have hl' : Tendsto (fun x : ℝ => (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa using hl
      change Tendsto logMoment (𝓝[>] (0 : ℝ)) (𝓝 (logMoment 0))
      have hzero : logMoment 0 = 0 := by simp [logMoment]
      rw [hzero]
      apply hl'.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hsq : (y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
        norm_num
      dsimp only [logMoment]
      rw [mul_pow, hsq]
      ring
    have he : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext y
      simp only [mem_Ici, mem_insert_iff, mem_Ioi]
      constructor
      · intro hy
        rcases lt_or_eq_of_le hy with hy | hy
        · exact Or.inr hy
        · exact Or.inl hy.symm
      · rintro (rfl | hy)
        · norm_num
        · exact hy.le
    rw [he]
    exact hGT.insert
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem momentVariance_continuousOn :
    ContinuousOn momentVariance (stdSimplex ℝ (Fin 3)) := by
  have hc (i : Fin 3) : ContinuousOn (fun r : Fin 3 → ℝ => logMoment (r i))
      (stdSimplex ℝ (Fin 3)) :=
    logMoment_continuousOn.comp (continuous_apply i).continuousOn (fun _ h => h.1 i)
  have hcH (i : Fin 3) : Continuous (fun r : Fin 3 → ℝ => Real.negMulLog (r i)) :=
    Real.continuous_negMulLog.comp (continuous_apply i)
  have hH : Continuous threeEntropy := by
    convert! ((hcH 0).add (hcH 1)).add (hcH 2) using 1
    ext r
    simp only [threeEntropy, Fin.sum_univ_three, Pi.add_apply]
  convert! (((hc 0).add (hc 1)).add (hc 2)).sub (hH.continuousOn.pow 2) using 1
  ext r
  simp only [momentVariance, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem variance_eq_moment (r : Fin 3 → ℝ) (hs : ∑ i, r i = 1) :
    (∑ i, r i * (Real.log (r i) + threeEntropy r) ^ 2) = momentVariance r := by
  have hlog : (∑ i, r i * Real.log (r i)) = -threeEntropy r := by
    simp only [threeEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hi (i : Fin 3) : r i * (Real.log (r i) + threeEntropy r) ^ 2 =
      r i * Real.log (r i) ^ 2 + 2 * threeEntropy r * (r i * Real.log (r i)) +
        threeEntropy r ^ 2 * r i := by ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hlog, hs]
  dsimp only [momentVariance, logMoment]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem logMoment_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logMoment (Real.log x ^ 2 + 2 * Real.log x) x := by
  have h := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx.ne').pow 2)
  convert! h using 1 <;> simp [logMoment]
  all_goals field_simp [hx.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem momentVariance_hasDerivAt_line (r v : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) :
    HasDerivAt (fun t : ℝ => momentVariance (r + t • v))
      (∑ i, v i * (Real.log (r i) ^ 2 +
        2 * (1 + threeEntropy r) * Real.log (r i) + 2 * threeEntropy r)) 0 := by
  have hA (i : Fin 3) : HasDerivAt (fun t : ℝ => logMoment ((r + t • v) i))
      ((Real.log (r i) ^ 2 + 2 * Real.log (r i)) * v i) 0 := by
    have hpos : 0 < r i + 0 * v i := by simpa using hr i
    convert! (logMoment_hasDerivAt hpos).comp 0
      (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i)) using 1 <;>
      simp [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hB (i : Fin 3) : HasDerivAt (fun t : ℝ => Real.negMulLog ((r + t • v) i))
      ((-Real.log (r i) - 1) * v i) 0 := by
    have hpos : 0 < r i + 0 * v i := by simpa using hr i
    convert! (Real.hasDerivAt_negMulLog hpos.ne').comp 0
      (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i)) using 1 <;>
      simp [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hM := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hA i)
  have hH := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hB i)
  have hh := hM.sub (hH.pow 2)
  convert! hh using 1 <;>
    simp only [momentVariance, threeEntropy, zero_smul, add_zero, Fin.sum_univ_three]
  all_goals ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem momentVariance_exchange (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (hs : ∑ i, r i = 1) (hmax : IsMaxOn momentVariance (stdSimplex ℝ (Fin 3)) r)
    (i j : Fin 3) :
    (Real.log (r i) - Real.log (r j)) *
      (Real.log (r i) + Real.log (r j) + 2 * (1 + threeEntropy r)) = 0 := by
  let v : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
  have hvs : ∑ k, v k = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [v, Pi.single_apply, Fin.sum_univ_three]
  have hpositive (k : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, 0 < (r + t • v) k := by
    have hc : ContinuousAt (fun t : ℝ => (r + t • v) k) 0 := by fun_prop
    have hgt : 0 < (r + (0 : ℝ) • v) k := by simpa only [zero_smul, add_zero] using hr k
    exact hc.tendsto.eventually (eventually_gt_nhds hgt)
  have hinto : ∀ᶠ t : ℝ in 𝓝 0, r + t • v ∈ stdSimplex ℝ (Fin 3) := by
    filter_upwards [hpositive 0, hpositive 1, hpositive 2] with t ht0 ht1 ht2
    change (∀ k, 0 ≤ (r + t • v) k) ∧ (∑ k, (r + t • v) k = 1)
    constructor
    · intro k
      fin_cases k
      · exact ht0.le
      · exact ht1.le
      · exact ht2.le
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hs, hvs, mul_zero, add_zero]
  have hlocal : IsLocalMax (fun t : ℝ => momentVariance (r + t • v)) 0 := by
    filter_upwards [hinto] with t ht
    have hm := hmax ht
    change momentVariance (r + t • v) ≤ momentVariance r at hm
    change momentVariance (r + t • v) ≤ momentVariance (r + (0 : ℝ) • v)
    simpa only [zero_smul, add_zero] using hm
  have hd := hlocal.hasDerivAt_eq_zero (momentVariance_hasDerivAt_line r v hr)
  have hform : (∑ k, v k * (Real.log (r k) ^ 2 +
        2 * (1 + threeEntropy r) * Real.log (r k) + 2 * threeEntropy r)) =
      (Real.log (r i) - Real.log (r j)) *
        (Real.log (r i) + Real.log (r j) + 2 * (1 + threeEntropy r)) := by
    fin_cases i <;> fin_cases j <;> simp [v, Pi.single_apply, Fin.sum_univ_three] <;> ring
  exact hform.symm.trans hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
/-- A genuine maximum on the complete closed simplex has at most two positive atom sizes. -/
theorem _root_.solution (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∃ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) ∧
      (∃ a b : ℝ, ∀ i, s i = 0 ∨ s i = a ∨ s i = b) ∧
      (∑ i, r i * (Real.log (r i) + threeEntropy r) ^ 2) ≤
        ∑ i, s i * (Real.log (s i) + threeEntropy s) ^ 2 := by
  have hrmem : r ∈ stdSimplex ℝ (Fin 3) := ⟨hr, hs⟩
  obtain ⟨s, hsmem, hmax⟩ := (isCompact_stdSimplex ℝ (Fin 3)).exists_isMaxOn
    ⟨r, hrmem⟩ momentVariance_continuousOn
  have hsnonneg : ∀ i, 0 ≤ s i := hsmem.1
  have hssum : ∑ i, s i = 1 := hsmem.2
  have htwo : ∃ a b : ℝ, ∀ i, s i = 0 ∨ s i = a ∨ s i = b := by
    by_cases h0 : s 0 = 0
    · refine ⟨s 1, s 2, ?_⟩
      intro i
      fin_cases i <;> simp [h0]
    by_cases h1 : s 1 = 0
    · refine ⟨s 0, s 2, ?_⟩
      intro i
      fin_cases i <;> simp [h1]
    by_cases h2 : s 2 = 0
    · refine ⟨s 0, s 1, ?_⟩
      intro i
      fin_cases i <;> simp [h2]
    have hspos : ∀ i, 0 < s i := by
      intro i
      fin_cases i
      · exact lt_of_le_of_ne (hsnonneg 0) (Ne.symm h0)
      · exact lt_of_le_of_ne (hsnonneg 1) (Ne.symm h1)
      · exact lt_of_le_of_ne (hsnonneg 2) (Ne.symm h2)
    by_cases h01 : s 0 = s 1
    · refine ⟨s 0, s 2, ?_⟩
      intro i
      fin_cases i <;> simp [← h01]
    by_cases h02 : s 0 = s 2
    · refine ⟨s 0, s 1, ?_⟩
      intro i
      fin_cases i <;> simp [← h02]
    have hlog01 : Real.log (s 0) ≠ Real.log (s 1) := by
      intro h
      exact h01 (Real.log_injOn_pos (hspos 0) (hspos 1) h)
    have hlog02 : Real.log (s 0) ≠ Real.log (s 2) := by
      intro h
      exact h02 (Real.log_injOn_pos (hspos 0) (hspos 2) h)
    have hfact01 := momentVariance_exchange s hspos hssum hmax 0 1
    have hfact02 := momentVariance_exchange s hspos hssum hmax 0 2
    have hsum01 := (mul_eq_zero.mp hfact01).resolve_left (sub_ne_zero.mpr hlog01)
    have hsum02 := (mul_eq_zero.mp hfact02).resolve_left (sub_ne_zero.mpr hlog02)
    have hlog12 : Real.log (s 1) = Real.log (s 2) := by linarith only [hsum01, hsum02]
    have h12 : s 1 = s 2 := Real.log_injOn_pos (hspos 1) (hspos 2) hlog12
    refine ⟨s 0, s 1, ?_⟩
    intro i
    fin_cases i <;> simp [← h12]
  refine ⟨s, hsnonneg, hssum, htwo, ?_⟩
  rw [variance_eq_moment r hs, variance_eq_moment s hssum]
  exact hmax hrmem
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
