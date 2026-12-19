-- Prove2me | solution 1 for CVQKD.Discrete.raisedGrade_null
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:58.576113+00:00
-- url     : https://prove2.me/submissions/a6bee235-a006-4c9d-a9eb-f971886d4b81

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Theorems.hex_84.hex_1a.Thm_CVQKD_Discrete_gradePoly_vector

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {M : Type*}

theorem solution (n : ℕ) (hn : 0 < n) (q : ℕ) (x : Space (ABModes n))
    (h : raisedGrade n q x = 0) : photons (ABModes n) (· = q) x = 0 := by
  rw [raisedGrade_apply] at h
  have he := polynomialVector_injective (h.trans (map_zero polynomialVector).symm)
  rw [← gradePoly_vector, (mul_eq_zero.mp he).resolve_left (radialPair_ne_zero n hn), map_zero]
