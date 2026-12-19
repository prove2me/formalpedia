-- Prove2me | Theorems.hex_35.hex_53.Thm_Aird2026_child_projUnit_quot
-- name    : Aird2026.child_projUnit_quot
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:23:25.337923+00:00
-- url     : https://prove2.me/theorems/35536553-d66f-520a-bae5-b5e43dfb4fd4
-- title:
--   Quotient of U/U^n by q-th powers is U/U^q
-- statement:
--   For q | n, (U/U^n)/(U/U^n)^q is isomorphic to U/U^q since U^q contains U^n.
-- source:
--   child lemma of Aird2026.cor_proj_unit_rank_odd

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups
open Aird2026

theorem Aird2026.child_projUnit_quot (n m q : ℕ) (hm : 2 ≤ m) (hq : q.Prime) (hqn : q ∣ n) (Q : Type) [CommGroup Q] (e : ((ZMod m)ˣ ⧸ powSubgroup n m) ≃* Q) :
    grank (Q ⧸ (powMonoidHom q : Q →* Q).range) = grank ((ZMod m)ˣ ⧸ powSubgroup q m) := by sorry
