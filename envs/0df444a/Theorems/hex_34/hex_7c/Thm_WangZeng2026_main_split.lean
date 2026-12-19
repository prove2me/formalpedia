-- Prove2me | Theorems.hex_34.hex_7c.Thm_WangZeng2026_main_split
-- name    : WangZeng2026.main_split
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:55:53.326576+00:00
-- url     : https://prove2.me/theorems/347c7467-5141-54ed-a41c-43bd66cd44c0
-- title:
--   Theorem 1: minimum out-degree 4k forces a (k,1)-partition, so F(k,1) <= 4k
-- statement:
--   For k >= 1, every nonempty loopless digraph with minimum out-degree at least 4k has a partition V = R ⊔ B into nonempty sets with δ+(D[R]) >= k and δ+(D[B]) >= 1.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Theorem 1

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem main_split {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (hk : 1 ≤ k) (hl : Loopless D)
    (hd : MinOutGE D univ (4 * k)) : HasPartition D k 1 := by
  sorry

end WangZeng2026
