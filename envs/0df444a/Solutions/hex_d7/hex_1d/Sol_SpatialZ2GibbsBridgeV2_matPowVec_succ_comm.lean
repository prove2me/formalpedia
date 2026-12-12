-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.matPowVec_succ_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:55:57.34729+00:00
-- url     : https://prove2.me/submissions/cb206fa2-6d47-430d-b72d-909057031bec

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (K : Nat → Nat → Int) (n : Nat) (u : Nat → Int) :
    matPowVec d K (n + 1) u = matPowVec d K n (matVec d K u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change matVec d K (matPowVec d K (n + 1) u) = matVec d K (matPowVec d K n (matVec d K u))
    rw [ih]
