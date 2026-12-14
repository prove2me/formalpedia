-- Prove2me | Theorems.hex_35.hex_55.Thm_Esgk_ShellBalance_covers_3
-- name    : Esgk.ShellBalance.covers_3
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:47:27.141406+00:00
-- url     : https://prove2.me/theorems/3555b47f-1f69-5c5b-926b-6c8ef7d63a22
-- title:
--   Weighted shells in radial cell 4 of 9
-- statement:
--   For centers with normalized radius between $(24)/30$ and $(25)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 4 of 9. Lean declaration Esgk.ShellBalance.covers_3.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_3 : Covers shellWeights 3 0 180 := by sorry
