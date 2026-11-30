-- Prove2me | Theorems.hex_1c.hex_3d.Thm_Scott1980_Neighborhood_diagFixed_masterIdx
-- name    : Scott1980.Neighborhood.diagFixed_masterIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:34.433269+00:00
-- url     : https://prove2.me/theorems/1c3de899-4cf0-51d7-bfe6-a32c25fcb38f
-- title:
--   Neighborhood: diag Fixed master Idx
-- statement:
--   **The base case: `P.masterIdx` is always `DiagFixed`.** `P.X P.masterIdx = V.master`
--   (`masterIdx_spec`), and `a.rel V.master V.master` holds for every approximable map (`master_rel`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L83-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L83-L86

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.diagFixed_masterIdx (a : ApproximableMap V V) : DiagFixed P a P.masterIdx := by sorry
