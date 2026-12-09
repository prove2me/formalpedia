-- Prove2me | solution 1 for Hodge1Core.pellW_mono_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:21:40.408996+00:00
-- url     : https://prove2.me/submissions/fbe20fab-f32b-4266-8e24-3b1c4584cb49

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    pellW n ≤ pellW (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : pellW (k + 1 + 1) = 4 * pellW (k + 1) - pellW k := rfl
    rw [h]
    omega
