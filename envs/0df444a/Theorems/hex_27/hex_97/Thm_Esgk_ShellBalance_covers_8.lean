-- Prove2me | Theorems.hex_27.hex_97.Thm_Esgk_ShellBalance_covers_8
-- name    : Esgk.ShellBalance.covers_8
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:50:05.133515+00:00
-- url     : https://prove2.me/theorems/27977e01-16d6-51bb-ba25-ec0f041ae2e4
-- title:
--   Weighted shells in radial cell 9 of 9
-- statement:
--   For centers with normalized radius between $(29)/30$ and $(30)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 9 of 9. Lean declaration Esgk.ShellBalance.covers_8.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_8 : Covers shellWeights 8 0 180 := by sorry
