-- Prove2me | Theorems.hex_3b.hex_f7.Thm_PvsNP_OldAnchorShortSuffix_short_suffix_unique
-- name    : PvsNP.OldAnchorShortSuffix.short_suffix_unique
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:05:08.954454+00:00
-- url     : https://prove2.me/theorems/3bf7b2ab-2471-5155-ad7f-2d0fb658b8e0
-- title:
--   Small selector fibers determine a completion with few relevant coordinates
-- statement:
--   Two Boolean tables use k selector coordinates and an arbitrary payload coordinate. On each payload row, each table depends on at most d selectors. The dependency sets may differ. If they agree outside a missing set containing fewer than 2^(k−d) assignments on each payload row, the two tables are equal.
-- source:
--   Short-suffix completions of exact circuit minimization below a known near-saturated cofactor.

import Mathlib

set_option autoImplicit false

theorem PvsNP.OldAnchorShortSuffix.short_suffix_unique {Bit : Type} [Fintype Bit] [DecidableEq Bit] {Payload : Type} (F G : (Bit → Bool) → Payload → Bool)
    (d : ℕ) (unread : Payload → Finset (Bit → Bool))
    (small : ∀ u, (unread u).card < (2 : ℕ) ^ (Fintype.card Bit - d))
    (boundedF : ∀ u, ∃ sites : Finset Bit, sites.card ≤ d ∧
      ∀ x y : Bit → Bool, (∀ i ∈ sites, x i = y i) → F x u = F y u)
    (boundedG : ∀ u, ∃ sites : Finset Bit, sites.card ≤ d ∧
      ∀ x y : Bit → Bool, (∀ i ∈ sites, x i = y i) → G x u = G y u)
    (agreeOutside : ∀ a u, a ∉ unread u → F a u = G a u) : F = G := by sorry
