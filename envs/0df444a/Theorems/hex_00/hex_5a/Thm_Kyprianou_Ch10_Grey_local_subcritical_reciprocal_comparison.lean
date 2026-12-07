-- Prove2me | Theorems.hex_00.hex_5a.Thm_Kyprianou_Ch10_Grey_local_subcritical_reciprocal_comparison
-- name    : Kyprianou.Ch10.Grey.local_subcritical_reciprocal_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:05:54.782509+00:00
-- url     : https://prove2.me/theorems/005aba5a-be2c-5c3c-8f51-04729019887a
-- title:
--   Subcritical reciprocal gap is comparable to the branching remainder near zero
-- statement:
--   Convexity gives a lower linear bound and the finite positive slope gives a local upper linear bound. The two nonnegative kernels then differ by bounded positive factors.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.local_subcritical_reciprocal_comparison (T : Mechanism.Parameters) (hk : T.killing = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    ∃ ε : Time, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < (ε : ℝ) →
      let ψ := Mechanism.psi T s.toNNReal
      let d := (ψ - ρ*s)/s^2
      let R := 1/(ρ*s) - 1/ψ
      0 ≤ d ∧ d/(2*ρ^2) ≤ R ∧ R ≤ d/ρ^2 := by sorry
