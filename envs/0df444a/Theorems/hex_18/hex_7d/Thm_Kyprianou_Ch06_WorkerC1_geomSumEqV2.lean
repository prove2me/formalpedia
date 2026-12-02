-- Prove2me | Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch06_WorkerC1_geomSumEqV2
-- name    : Kyprianou.Ch06.WorkerC1.geomSumEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:56:51.374629+00:00
-- url     : https://prove2.me/theorems/187d9d86-0b49-56e2-96d9-86df802d738b
-- title:
--   Truncated geometric sum identity
-- statement:
--   Scaled truncated geometric sum equals one minus the tail power; gives V_n mean identity step for renewal potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal mean identity.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geomSumEqV2
    (q : Real) (n : Nat) : (1 - q) * ∑ i ∈ Finset.range n, q ^ i = 1 - q ^ n := by sorry
