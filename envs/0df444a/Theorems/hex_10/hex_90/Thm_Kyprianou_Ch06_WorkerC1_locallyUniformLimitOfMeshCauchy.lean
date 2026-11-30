-- Prove2me | Theorems.hex_10.hex_90.Thm_Kyprianou_Ch06_WorkerC1_locallyUniformLimitOfMeshCauchy
-- name    : Kyprianou.Ch06.WorkerC1.locallyUniformLimitOfMeshCauchy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:38:01.403296+00:00
-- url     : https://prove2.me/theorems/1090c17a-6dc6-5f0f-9725-58c1e3dc804b
-- title:
--   Locally uniform completion of almost surely Cauchy nonnegative paths
-- statement:
--   A sequence of nonnegative random paths that is almost surely uniformly Cauchy on each compact time interval has an almost surely locally uniform limit.
-- source:
--   Completeness of nonnegative reals.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.locallyUniformLimitOfMeshCauchy
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (A : Nat → NNReal → Omega → NNReal)
    (h : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → ∀ t : NNReal, t ≤ b →
        dist (A n t w) (A m t w) < e) :
    ∃ L : NNReal → Omega → NNReal, ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b → dist (A n t w) (L t w) < e := by
  sorry
