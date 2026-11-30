-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.sum_interiorNeighbors_sineMode
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:28:02.909365+00:00
-- url     : https://prove2.me/submissions/87bb7e3b-f291-4488-b551-88f832b20413

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open scoped BigOperators
open Real Polynomial.Chebyshev MarkovScattering.ChebyshevChamber

private theorem fourNeighborSine    (x y u v : ℝ) :
    Real.sin (x + u) * Real.sin y + Real.sin (x - u) * Real.sin y +
      Real.sin x * Real.sin (y + v) + Real.sin x * Real.sin (y - v) =
    (2 * Real.cos u + 2 * Real.cos v) * Real.sin x * Real.sin y := by
  simp only [Real.sin_add, Real.sin_sub]
  ring

private theorem boundary_mode_zero (d k j : ℤ) (hd : 0 < d) (hj : j = 0 ∨ j = d) :
    sin ((k : ℝ) * gridAngle d j) = 0 := by
  rcases hj with hj | hj
  · simp [hj, gridAngle]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hj, gridAngle, mul_div_cancel₀ _ hd', sin_int_mul_pi]

private theorem mode_at_neighbor_eq (m n a b : ℤ) (k z : ℤ × ℤ)
    (ha : 0 < a) (ha' : a < m) (hb : 0 < b) (hb' : b < n)
    (hodd : (a + b) % 2 = 1) (hz : z ∈ axialNeighbors a b) :
    (if 0 < z.1 ∧ z.1 < m ∧ 0 < z.2 ∧ z.2 < n ∧ (z.1 + z.2) % 2 = 0
      then sineMode m n k z else 0) = sineMode m n k z := by
  have hrange : 0 ≤ z.1 ∧ z.1 ≤ m ∧ 0 ≤ z.2 ∧ z.2 ≤ n ∧ (z.1 + z.2) % 2 = 0 := by
    simp only [axialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp <;> omega
  split
  · rfl
  · rename_i hn
    have hboundary : (z.1 = 0 ∨ z.1 = m) ∨ (z.2 = 0 ∨ z.2 = n) := by omega
    rcases hboundary with h | h
    · rw [sineMode, boundary_mode_zero m k.1 z.1 (ha.trans ha') h, zero_mul]
    · rw [sineMode, boundary_mode_zero n k.2 z.2 (hb.trans hb') h, mul_zero]

theorem solution (m n a b : ℤ) (k : ℤ × ℤ)
    (ha : 0 < a) (ha' : a < m) (hb : 0 < b) (hb' : b < n)
    (hodd : (a + b) % 2 = 1) :
    (∑ z ∈ interiorNeighbors m n a b, sineMode m n k z) =
      sineMultiplier m n k * sineMode m n k (a, b) := by
  classical
  rw [interiorNeighbors, Finset.sum_filter]
  calc
    _ = ∑ z ∈ axialNeighbors a b, sineMode m n k z := by
      exact Finset.sum_congr rfl fun z hz => mode_at_neighbor_eq m n a b k z ha ha' hb hb' hodd hz
    _ = _ := by
      have hx : ((a + 1, b) : ℤ × ℤ) ∉ ({(a - 1, b), (a, b + 1), (a, b - 1)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hx' : ((a - 1, b) : ℤ × ℤ) ∉ ({(a, b + 1), (a, b - 1)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hy : ((a, b + 1) : ℤ × ℤ) ∉ ({(a, b - 1)} : Finset _) := by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        omega
      have add_phase (d j r : ℤ) :
          (r : ℝ) * gridAngle d (j + 1) = (r : ℝ) * gridAngle d j + gridAngle d r := by
        unfold gridAngle
        push_cast
        ring
      have sub_phase (d j r : ℤ) :
          (r : ℝ) * gridAngle d (j - 1) = (r : ℝ) * gridAngle d j - gridAngle d r := by
        unfold gridAngle
        push_cast
        ring
      rw [axialNeighbors, Finset.sum_insert hx, Finset.sum_insert hx', Finset.sum_insert hy,
        Finset.sum_singleton]
      simp only [sineMode, sineMultiplier, add_phase, sub_phase]
      rw [← add_assoc, ← add_assoc]
      simpa only [mul_assoc] using fourNeighborSine
        ((k.1 : ℝ) * gridAngle m a) ((k.2 : ℝ) * gridAngle n b)
        (gridAngle m k.1) (gridAngle n k.2)
