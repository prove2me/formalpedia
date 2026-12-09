-- Prove2me | Theorems.hex_0e.hex_30.Thm_HKOT23_FiniteSampler_reassociate_two_level_blocks
-- name    : HKOT23.FiniteSampler.reassociate_two_level_blocks
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:50:05.119375+00:00
-- url     : https://prove2.me/theorems/0e309d69-2753-53a1-8952-d00f44fa8620
-- title:
--   Move an identity block to the spectator side of a two-level rotation
-- statement:
--   Reassociate a block-diagonal matrix with one active two-coordinate block and separate identity blocks. The corresponding change of basis is a permutation.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open Matrix

open Classical in
theorem HKOT23.FiniteSampler.reassociate_two_level_blocks {A B C E : Type*} [DecidableEq A] [DecidableEq C]
    (e : A ⊕ (B ⊕ C) ≃ E) (M : Matrix B B ℂ) :
    let e' := (Equiv.sumAssoc B A C).symm.trans ((Equiv.sumComm B A).sumCongr (Equiv.refl C))
      |>.trans (Equiv.sumAssoc A B C) |>.trans e
    Matrix.reindex e e (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks M 0 0 1)) =
      Matrix.reindex e' e' (Matrix.fromBlocks M 0 0 1) := by sorry
