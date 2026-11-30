-- Prove2me | Theorems.hex_42.hex_34.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshFiniteAtomicRepresentation
-- name    : Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:24.067729+00:00
-- url     : https://prove2.me/theorems/42344f73-58fe-504f-a216-d8f5e19de0bb
-- title:
--   Finite atomic representation of positive-spacing delayed contact mesh
-- statement:
--   A positive-spacing extended epoch sequence has a finite support of distinct finite epoch times below any fixed horizon. Filtering this support at any earlier time preserves both the original prefix count and the exponential discounted prefix sum.
-- source:
--   Finite support representation for contact mesh convergence.

import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1))
    (b : NNReal) :
    ∃ U : Finset NNReal, (∀ u ∈ U, u ≤ b) ∧
      ∀ (t : NNReal), t ≤ b →
        (U.filter (fun u => u ≤ t)).card = {i : Nat | x i ≤ (t : WithTop NNReal)}.ncard ∧
        (∑' i : Nat, if x i ≤ (t : WithTop NNReal) then
          (if x i = ⊤ then 0 else Real.exp (-(((x i).untopD 0 : NNReal) : Real))) else 0) =
        ∑ u ∈ U.filter (fun u => u ≤ t), Real.exp (-(u : Real)) := by
  sorry
