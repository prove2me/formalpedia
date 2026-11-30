-- Prove2me | Theorems.hex_45.hex_d2.Thm_DeciSigma1_Holes_Tail_le_longestPeriodicSuffixLength
-- name    : DeciSigma1.Holes.Tail.le_longestPeriodicSuffixLength
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:54:31.707453+00:00
-- url     : https://prove2.me/theorems/45d29e67-d118-4343-8d27-c322dde8bc75
-- title:
--   Tail: le longest Periodic Suffix Length
-- statement:
--   The Tail construction uses the le longest Periodic Suffix Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Tail/Levels.lean#L447-L454
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Tail/Levels.lean#L447-L454

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_b4.hex_6c.Def_LeanPool_DeciSigma1_Holes_Periodic_Basic
public import Definitions.hex_77.hex_77.Def_LeanPool_DeciSigma1_Holes_Tail_ClosedFactors
public import Mathlib.Order.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Algebra.GroupWithZero.Nat
public import Definitions.hex_a0.hex_5f.Def_LeanPool_DeciSigma1_Holes_Tail_Levels
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Holes.Periodic DeciSigma1.Readers DeciSigma1.Words
variable {α S : Type} {k : ℕ}

theorem DeciSigma1.Holes.Tail.le_longestPeriodicSuffixLength [DecidableEq α] {w : List α} {E p s : ℕ} (hp : 0 < p)
    (hpE : p ≤ E)
    (hs : s ≤ w.length) (h : PeriodicOn w p s w.length) : w.length - s ≤
        longestPeriodicSuffixLength E w := by sorry
