-- Prove2me | Theorems.hex_38.hex_cc.Thm_MindUploadOpen_ConvexCodes_polytope_implies_open_convex
-- name    : MindUploadOpen.ConvexCodes.polytope_implies_open_convex
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:30:19.853429+00:00
-- url     : https://prove2.me/theorems/38ccd8fc-d126-5ea0-9730-bd3b2f4527b6
-- title:
--   Realization by polytope interiors is an open convex realization
-- statement:
--   For any number of neurons $n$, dimension $d$, and neural code $C$, if there is a $d$-dimensional realization by interiors of convex hulls of finite vertex sets, then there is a realization by open convex sets in the same dimension.
-- source:
--   開多面体凸コードの定義から従う基礎的な包含です。原著の番号付き定理としては主張しません。https://arxiv.org/html/2002.03542v2 ; Mathlib.Analysis.Convex.Topology

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes

open scoped BigOperators

theorem MindUploadOpen.ConvexCodes.polytope_implies_open_convex
    (n d : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.ConvexCodes.PolytopeIn n d C) :
    MindUploadOpen.ConvexCodes.OpenConvexIn n d C := by
  sorry
