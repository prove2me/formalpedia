-- Prove2me | Theorems.hex_45.hex_80.Thm_FiniteLP_Rat_fin_farkas
-- name    : FiniteLP.Rat.fin_farkas
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:28:13.528477+00:00
-- url     : https://prove2.me/theorems/45805818-501e-5f77-9031-6156b88ea65c
-- title:
--   Rat: fin farkas
-- statement:
--   **Farkas' lemma / Fourier--Motzkin elimination over `ℚ`**, for variables
--   indexed by `Fin n`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L112-L299
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L112-L299

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}

theorem FiniteLP.Rat.fin_farkas :
    ∀ (n : ℕ) {J : Type u} [Fintype J] (M : J → Fin n → ℚ) (b : J → ℚ),
      (∃ x : Fin n → ℚ, Sat M b x) ∨ (∃ y : J → ℚ, Cert M b y) := by sorry
