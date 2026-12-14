-- Prove2me | Theorems.hex_11.hex_24.Thm_Esgk_ShellBalance_covers_0
-- name    : Esgk.ShellBalance.covers_0
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:44:48.233498+00:00
-- url     : https://prove2.me/theorems/1124eaa2-db33-5434-9e2a-a2edefab9c02
-- title:
--   Weighted shells in radial cell 1 of 9
-- statement:
--   For centers with normalized radius between $(21)/30$ and $(22)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 1 of 9. Lean declaration Esgk.ShellBalance.covers_0.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_0 : Covers shellWeights 0 0 180 := by sorry
