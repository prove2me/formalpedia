-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleKernel_retilt
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:41:53.389447+00:00
-- url     : https://prove2.me/submissions/f8ed96a9-b8ec-4365-a674-041cd513d2d1

import Definitions.hex_ab.hex_3a.Def_MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Theorems.hex_10.hex_6b.Thm_MarkovScattering_Spacetime_cycleEnergy_pos
import Theorems.hex_c2.hex_00.Thm_MarkovScattering_Spacetime_cycleNeighbors_ne
import Theorems.hex_7f.hex_14.Thm_MarkovScattering_Spacetime_cycleWeight_row_sum

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
/-- Adding a rapidity parameter implements entrywise exponential displacement tilt. -/
private theorem cycleWeight_add_tilt (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x y : ZMod n) :
    cycleWeight n (η + s) x y =
      Real.exp (s * cycleDisplacement n x y) * cycleWeight n η x y := by
  have h := cycleNeighbors_ne n hn x
  by_cases hp : y = x + 1
  · simp [cycleWeight, cycleDisplacement, hp, h, Real.exp_add, mul_comm]
  · by_cases hm : y = x - 1
    · simp [cycleWeight, cycleDisplacement, hm, h.symm, neg_add_rev, Real.exp_add, mul_comm]
    · simp [cycleWeight, cycleDisplacement, hp, hm]
/-- A tilt of any normalized kernel in the family reweights and renormalizes its row
to the kernel with the sum of the two rapidities. -/
private theorem _root_.archivePortProof (n : ℕ) [NeZero n] (hn : 3 ≤ n) (η s : ℝ) (x y : ZMod n) :
    cycleKernel n (η + s) x y =
      (Real.exp (s * cycleDisplacement n x y) * cycleKernel n η x y) /
      (∑ z : ZMod n, Real.exp (s * cycleDisplacement n x z) * cycleKernel n η x z) := by
  have hterm (z : ZMod n) :
      Real.exp (s * cycleDisplacement n x z) * cycleKernel n η x z =
      cycleWeight n (η + s) x z / cycleEnergy η := by
    rw [cycleWeight_add_tilt n hn η s x z, cycleKernel, mul_div_assoc]
  simp only [hterm]
  unfold cycleKernel
  simp only [div_eq_mul_inv, ← Finset.sum_mul, cycleWeight_row_sum]
  field_simp [(cycleEnergy_pos η).ne', (cycleEnergy_pos (η + s)).ne']
end
end MarkovScattering.Spacetime
theorem solution :
  ∀ (n : ℕ) [inst : NeZero.{0} n],
    LE.le.{0} 3 n →
      ∀ (η s : ℝ) (x y : ZMod n),
        Eq.{1} (MarkovScattering.Spacetime.cycleKernel n (HAdd.hAdd.{0, 0, 0} η s) x y)
          (HDiv.hDiv.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x y)))
              (MarkovScattering.Spacetime.cycleKernel n η x y))
            (∑ z,
              HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x z)))
                (MarkovScattering.Spacetime.cycleKernel n η x z))) := @archivePortProof
