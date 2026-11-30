-- Prove2me | solution 1 for DeciSigma1.Holes.Periodic.AdmissibleDeletion.zero_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:47:58.045974+00:00
-- url     : https://prove2.me/submissions/f3fbb1ee-c5e8-40bb-ae73-edf2c4c81c54

module
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_b9.hex_ee.Def_LeanPool_DeciSigma1_Holes_Periodic_Pieces
public import Theorems.hex_49.hex_83.Thm_DeciSigma1_Holes_Periodic_Piece_period_pos
public import Theorems.hex_d9.hex_d1.Thm_DeciSigma1_Holes_Periodic_d_le_boundaryMargin
public import Theorems.hex_43.hex_9a.Thm_DeciSigma1_Holes_Periodic_mem_deletedPositions


set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Readers DeciSigma1.Words
open DeciSigma1.Readers.Table
variable {α S : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α} {ρ : List α}
open DeciSigma1.Holes.Periodic.AdmissibleDeletion
variable {N : ℕ} {x : Piece W ρ.length → ℕ} (hx : AdmissibleDeletion W ρ N x)
include hx
omit hx
namespace DeciSigma1.Holes.Periodic.AdmissibleDeletion
theorem _root_.solution (l : Fin k) :
    0 ∉ deletedPositions W ρ N x l := by
  intro hp
  obtain ⟨R, _, _, h1, _⟩ := mem_deletedPositions.mp hp
  have := Periodic.d_le_boundaryMargin N ρ.length; have := R.period_pos; omega
end DeciSigma1.Holes.Periodic.AdmissibleDeletion
