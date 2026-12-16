-- Prove2me | Theorems.hex_3f.hex_21.Thm_Lu2026OA_dm_of_admissible
-- name    : Lu2026OA.dm_of_admissible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:32.463341+00:00
-- url     : https://prove2.me/theorems/3f218605-0251-569d-9ede-ecd0ec197c1b
-- title:
--   Lemma 3.3 re-indexed: admissible sets give HasDMAdder
-- statement:
--   Over a finite abelian group of odd order, any admissible set yields a four-row difference matrix with an adder whose columns are indexed by the group (re-indexing the columns by x0).
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 3.3 and Section 3

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem dm_of_admissible {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (L : Finset (Quad G)) (hL : IsAdmissible L) :
    HasDMAdder G := by
  sorry

end Lu2026OA
