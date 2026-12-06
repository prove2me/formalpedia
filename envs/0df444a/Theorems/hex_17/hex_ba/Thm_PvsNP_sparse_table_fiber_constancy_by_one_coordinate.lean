-- Prove2me | Theorems.hex_17.hex_ba.Thm_PvsNP_sparse_table_fiber_constancy_by_one_coordinate
-- name    : PvsNP.sparse_table_fiber_constancy_by_one_coordinate
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:52.300296+00:00
-- url     : https://prove2.me/theorems/17ba49dd-effa-5e4e-aeb9-d9c0d941fac6
-- title:
--   Sparse table congruence is determined by single-coordinate changes
-- statement:
--   A finite product of allowed coordinates has a coordinate-wise quotient map. A partial effect table, with a fixed fallback at missing keys, is constant on product fibers exactly when changing one coordinate within its class preserves the effect in every context with an explicit row at one endpoint.
-- source:
--   Product-coordinate argument for sparse finite transition tables.

import Mathlib

theorem PvsNP.sparse_table_fiber_constancy_by_one_coordinate {I : Type} [Fintype I] [DecidableEq I]
    {Local Label : I → Type} {Effect : Type}
    (allowed : (i : I) → Local i → Prop) (project : (i : I) → Local i → Label i)
    (table : ((i : I) → Local i) → Option Effect) (fallback : Effect) :
    (∀ x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, project i (x i) = project i (y i)) →
      (table x).getD fallback = (table y).getD fallback) ↔
    (∀ (k : I) x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, i ≠ k → x i = y i) → project k (x k) = project k (y k) →
      (table x).isSome = true ∨ (table y).isSome = true →
      (table x).getD fallback = (table y).getD fallback) := by sorry
