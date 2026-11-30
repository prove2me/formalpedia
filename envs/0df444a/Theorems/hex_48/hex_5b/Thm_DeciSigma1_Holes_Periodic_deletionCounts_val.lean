-- Prove2me | Theorems.hex_48.hex_5b.Thm_DeciSigma1_Holes_Periodic_deletionCounts_val
-- name    : DeciSigma1.Holes.Periodic.deletionCounts_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:56:08.359374+00:00
-- url     : https://prove2.me/theorems/485b34c8-d2a2-4207-bce3-4b8123d20d63
-- title:
--   Periodic: deletion Counts val
-- statement:
--   The Periodic construction uses the deletion Counts val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Bound.lean#L171-L172
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Bound.lean#L171-L172

module
public import Mathlib.Tactic.Positivity.Basic
public import Definitions.hex_3d.hex_b9.Def_LeanPool_DeciSigma1_Arithmetic_DifferenceConstraints
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Order.Nat
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Linarith
public import Definitions.hex_6d.hex_8f.Def_LeanPool_DeciSigma1_Holes_Periodic_Bound
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Arithmetic DeciSigma1.Words
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α} {ρ : List α}
variable {N : ℕ} {z : {P // P ∈ piecesOf W ρ} → ℤ}

theorem DeciSigma1.Holes.Periodic.deletionCounts_val (P : {P // P ∈ piecesOf W ρ}) :
    deletionCounts z P.val = (-z P).toNat := by sorry
