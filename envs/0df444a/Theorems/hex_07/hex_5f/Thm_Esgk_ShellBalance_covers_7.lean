-- Prove2me | Theorems.hex_07.hex_5f.Thm_Esgk_ShellBalance_covers_7
-- name    : Esgk.ShellBalance.covers_7
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:49:43.706154+00:00
-- url     : https://prove2.me/theorems/075f3355-7c4e-5643-a386-c46efe012011
-- title:
--   Weighted shells in radial cell 8 of 9
-- statement:
--   For centers with normalized radius between $(28)/30$ and $(29)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 8 of 9. Lean declaration Esgk.ShellBalance.covers_7.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_7 : Covers shellWeights 7 0 180 := by sorry
