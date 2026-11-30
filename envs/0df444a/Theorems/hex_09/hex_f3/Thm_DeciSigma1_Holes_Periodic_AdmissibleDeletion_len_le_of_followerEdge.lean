-- Prove2me | Theorems.hex_09.hex_f3.Thm_DeciSigma1_Holes_Periodic_AdmissibleDeletion_len_le_of_followerEdge
-- name    : DeciSigma1.Holes.Periodic.AdmissibleDeletion.len_le_of_followerEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:46:05.146567+00:00
-- url     : https://prove2.me/theorems/09f35af6-d4e1-4bdb-ac7c-433a6d8c5423
-- title:
--   Admissible Deletion: len le of follower Edge
-- statement:
--   The Admissible Deletion construction uses the len le of follower Edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L859-L868
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Periodic/Pieces.lean#L859-L868

module
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_b9.hex_ee.Def_LeanPool_DeciSigma1_Holes_Periodic_Pieces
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

theorem DeciSigma1.Holes.Periodic.AdmissibleDeletion.len_le_of_followerEdge {P Q : Piece W ρ.length} (hP : P ∈ piecesOf W ρ)
    (hQ : Q ∈ piecesOf W ρ)
    (hG : FollowerEdge P Q)
        (hle : retainedLength (N := N) (x := x) P ≤ retainedLength (N := N) (x := x) Q) :
    P.len ≤ Q.len := by sorry
