-- Prove2me | solution 2 for StableMatchingBounds.geometricMeasure_Ici
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:00:51.166812+00:00
-- url     : https://prove2.me/submissions/1e980a17-790f-41eb-a2d3-122dbae8bb79

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 幾何分布における失敗回数 `k` の確率質量。 -/
private theorem geometricMeasure_singleton {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {k} = ENNReal.ofReal ((1 - x) ^ k * x) := by
  exact ProbabilityTheory.geometricMeasure_singleton
    (p := ⟨x, hx.1.le, hx.2.le⟩) (fun h => hx.1.ne' (congrArg Subtype.val h)) k

end StableMatchingBounds

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici k) =
      ENNReal.ofReal ((1 - x) ^ k) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  let shift : ℕ ≃ (Set.Ici k : Set ℕ) :=
    { toFun := fun j => ⟨k + j, Nat.le_add_right k j⟩
      invFun := fun j => j.val - k
      left_inv := fun j => Nat.add_sub_cancel_left k j
      right_inv := fun j => Subtype.ext (Nat.add_sub_of_le j.property) }
  have hMass (j : ℕ) : μ {j} = ENNReal.ofReal ((1 - x) ^ j * x) :=
    geometricMeasure_singleton hx j
  have hTotal : (∑' j : ℕ, μ {j}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  change μ (Set.Ici k) = _
  rw [← μ.tsum_indicator_apply_singleton _ measurableSet_Ici, ← tsum_subtype,
    ← shift.tsum_eq (fun j : Set.Ici k => μ {j.val})]
  have hShift (j : ℕ) : μ {(shift j).val} = ENNReal.ofReal ((1 - x) ^ k) * μ {j} := by
    rw [hMass, hMass]
    change ENNReal.ofReal ((1 - x) ^ (k + j) * x) =
      ENNReal.ofReal ((1 - x) ^ k) * ENNReal.ofReal ((1 - x) ^ j * x)
    rw [pow_add, mul_assoc, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hx.2.le) _)]
  simp_rw [hShift]
  rw [ENNReal.tsum_mul_left, hTotal, mul_one]
