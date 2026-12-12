-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:53:44.880008+00:00
-- url     : https://prove2.me/submissions/652ca5b6-9415-4ec0-bf46-3fe2cf10ce34

import Mathlib
import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (x : Int) : 0 ≤ x * x := by exact _root_.mul_self_nonneg x
