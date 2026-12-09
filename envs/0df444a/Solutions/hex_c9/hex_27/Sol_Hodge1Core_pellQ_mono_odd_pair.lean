-- Prove2me | solution 1 for Hodge1Core.pellQ_mono_odd_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:21:57.27669+00:00
-- url     : https://prove2.me/submissions/572c2c97-91e0-43bf-99a2-76a63d8b12e7

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    pellQ n ≤ pellQ (n + 1) ∧ pellQ n % 2 = 1 ∧ pellQ (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hle, h0, h1⟩
    have h : pellQ (k + 1 + 1) = 4 * pellQ (k + 1) - pellQ k := rfl
    rw [h]
    refine ⟨by omega, h1, by omega⟩
