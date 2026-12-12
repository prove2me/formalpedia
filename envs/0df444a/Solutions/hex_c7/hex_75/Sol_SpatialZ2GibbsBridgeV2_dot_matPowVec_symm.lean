-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.dot_matPowVec_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:56:13.931216+00:00
-- url     : https://prove2.me/submissions/8fbe1332-9148-44de-9a6f-b456d815b30e

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_24.hex_49.Thm_SpatialZ2GibbsBridgeV2_dot_matVec_symm
import Theorems.hex_d7.hex_1d.Thm_SpatialZ2GibbsBridgeV2_matPowVec_succ_comm

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (K : Nat → Nat → Int)
    (hSym : ∀ i j, K i j = K j i) (n : Nat) (u v : Nat → Int) :
    dot d u (matPowVec d K n v) = dot d (matPowVec d K n u) v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    calc
      dot d u (matPowVec d K (n + 1) v)
          = dot d (matVec d K u) (matPowVec d K n v) := dot_matVec_symm d K hSym u _
      _ = dot d (matPowVec d K n (matVec d K u)) v := ih (matVec d K u) v
      _ = dot d (matPowVec d K (n + 1) u) v := by rw [← matPowVec_succ_comm]
