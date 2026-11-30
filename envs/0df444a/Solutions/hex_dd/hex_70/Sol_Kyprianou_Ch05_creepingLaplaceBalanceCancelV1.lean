-- Prove2me | solution 1 for Kyprianou.Ch05.creepingLaplaceBalanceCancelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:04:13.012791+00:00
-- url     : https://prove2.me/submissions/ec37f58c-37f9-43e0-a791-9818f49a719d

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Cancel the finite jump and killing terms in the Laplace mass balance using the triplet algebra. -/
theorem solution
    (C : ENNReal) (eta d θ p : ℝ) (he : 0 ≤ eta) (hd : 0 ≤ d)
    (ht : 0 < θ) (hp : 0 < p) (hj : 0 ≤ (p-eta-d*θ)/θ)
    (h : C + ((ENNReal.ofReal p)⁻¹ * ENNReal.ofReal ((p-eta-d*θ)/θ) +
      ENNReal.ofReal eta * (ENNReal.ofReal (1/θ) * (ENNReal.ofReal p)⁻¹)) =
      ENNReal.ofReal (1/θ)) :
    C = ENNReal.ofReal d * (ENNReal.ofReal p)⁻¹ := by
  have hi : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal p⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hp).symm
  let R := (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal ((p-eta-d*θ)/θ) +
      ENNReal.ofReal eta * (ENNReal.ofReal (1/θ) * (ENNReal.ofReal p)⁻¹)
  have hR : R ≠ ⊤ := by
    dsimp [R]
    rw [hi]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have heq : ENNReal.ofReal d * (ENNReal.ofReal p)⁻¹ + R = ENNReal.ofReal (1/θ) := by
    dsimp [R]
    rw [hi,← ENNReal.ofReal_mul hd,← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one ht.le),← ENNReal.ofReal_mul he,
      ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hp.le) hj)
        (mul_nonneg he (mul_nonneg (div_nonneg zero_le_one ht.le) (inv_nonneg.mpr hp.le))),
      ← ENNReal.ofReal_add (mul_nonneg hd (inv_nonneg.mpr hp.le))
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) hj)
          (mul_nonneg he (mul_nonneg (div_nonneg zero_le_one ht.le) (inv_nonneg.mpr hp.le))))]
    congr 1
    field_simp
    <;> ring
  have hh : C + R = ENNReal.ofReal d * (ENNReal.ofReal p)⁻¹ + R := h.trans heq.symm
  exact (ENNReal.add_right_inj hR).mp (by simpa only [add_comm] using hh)
