-- Prove2me | solution 2 for StableMatchingBounds.finiteEntropy_le_log_ncard_support
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:00:03.843961+00:00
-- url     : https://prove2.me/submissions/722d3d3f-4b28-4e16-81b2-c4f4c1c0115d

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy

open scoped ENNReal

namespace StableMatchingBounds

end StableMatchingBounds

open scoped ENNReal

open StableMatchingBounds


theorem solution {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) :
    finiteEntropy p hFinite ≤ Real.log (p.support.ncard : ℝ) := by
  classical
  let s := hFinite.toFinset
  let w (a : α) : ℝ := (p a).toReal
  have hPositive (a : α) (ha : a ∈ s) : 0 < w a :=
    ENNReal.toReal_pos ((p.mem_support_iff a).mp (hFinite.mem_toFinset.mp ha))
      (p.apply_ne_top a)
  have hSum : ∑ a ∈ s, w a = 1 := by
    have hMass : ∑ a ∈ s, p a = 1 := by
      calc
        ∑ a ∈ s, p a = ∑' a, p a := by
          symm
          apply tsum_eq_sum
          intro a ha
          exact (p.apply_eq_zero_iff a).mpr (fun h => ha (hFinite.mem_toFinset.mpr h))
        _ = 1 := p.tsum_coe
    change ∑ a ∈ s, (p a).toReal = 1
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hMass, ENNReal.toReal_one]
  have hJensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := s) (w := w) (p := fun a => (w a)⁻¹)
    (fun a ha => (hPositive a ha).le) hSum (fun a ha => inv_pos.mpr (hPositive a ha))
  have hCard : ∑ a ∈ s, w a • (w a)⁻¹ = (p.support.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hFinite]
    calc
      ∑ a ∈ s, w a • (w a)⁻¹ = ∑ _a ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [smul_eq_mul, mul_inv_cancel₀ (hPositive a ha).ne']
      _ = (hFinite.toFinset.card : ℝ) := by simp [s]
  calc
    finiteEntropy p hFinite = ∑ a ∈ s, w a • Real.log (w a)⁻¹ := by
      change (∑ a ∈ s, Real.negMulLog (w a)) = _
      apply Finset.sum_congr rfl
      intro a _
      simp [Real.negMulLog, Real.log_inv, smul_eq_mul]
    _ ≤ Real.log (∑ a ∈ s, w a • (w a)⁻¹) := hJensen
    _ = Real.log (p.support.ncard : ℝ) := congrArg Real.log hCard
