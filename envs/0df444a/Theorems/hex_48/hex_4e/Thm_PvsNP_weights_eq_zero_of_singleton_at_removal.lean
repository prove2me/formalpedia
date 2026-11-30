-- Prove2me | Theorems.hex_48.hex_4e.Thm_PvsNP_weights_eq_zero_of_singleton_at_removal
-- name    : PvsNP.weights_eq_zero_of_singleton_at_removal
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:34:21.579621+00:00
-- url     : https://prove2.me/theorems/484eb7a9-f682-4129-be13-6970b24b116d
-- title:
--   Successive singleton buckets rule out nonzero relations
-- statement:
--   Finitely many rows have weights in an additive commutative monoid. Each row has one bucket at every level and is assigned a removal level. At its removal level its bucket is distinct from the bucket of any other row removed at that level or later. If every bucket sum at every level vanishes, each individual weight vanishes.
-- source:
--   Support elimination in the incidence matrices of tabulation hashing.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

theorem PvsNP.weights_eq_zero_of_singleton_at_removal
    {Row Bucket Weight : Type*} [Fintype Row] [DecidableEq Bucket]
    [AddCommMonoid Weight] (stage : Row → ℕ) (bucket : ℕ → Row → Bucket)
    (weight : Row → Weight)
    (singleton : ∀ i j, stage i ≤ stage j → bucket (stage i) j = bucket (stage i) i → j = i)
    (zeroSums : ∀ level b, ∑ j ∈ Finset.univ.filter (fun j => bucket level j = b), weight j = 0) :
    ∀ i, weight i = 0 := by sorry
