-- Prove2me | Theorems.hex_3a.hex_5b.Thm_Kyprianou_Ch05_WorkerF_killedMassBalanceFromTail
-- name    : Kyprianou.Ch05.WorkerF.killedMassBalanceFromTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:22:17.735974+00:00
-- url     : https://prove2.me/theorems/3a5b3e4d-1337-534a-8d32-be4480881199
-- title:
--   killedMassBalanceFromTail
-- statement:
--   Use complement additivity of the finite potential and its total mass to obtain the exact killed passage mass balance.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedMassBalanceFromTail
    (V : Measure ℝ) [IsFiniteMeasure V] (eta : ℝ) (he : 0 < eta)
    (hMass : V univ = (ENNReal.ofReal eta)⁻¹)
    (C : ℝ → ENNReal) (hC : ∀ x, C x ≠ ⊤)
    (ht : ∀ x, 0 ≤ x → (C x).toReal = eta*(V (Ioi x)).toReal) :
    ∀ x, 0 ≤ x → C x + ENNReal.ofReal eta * V (Iic x) = 1 := by
  sorry
