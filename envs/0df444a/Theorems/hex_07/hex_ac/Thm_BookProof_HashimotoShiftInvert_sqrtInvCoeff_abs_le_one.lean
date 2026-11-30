-- Prove2me | Theorems.hex_07.hex_ac.Thm_BookProof_HashimotoShiftInvert_sqrtInvCoeff_abs_le_one
-- name    : BookProof.HashimotoShiftInvert.sqrtInvCoeff_abs_le_one
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-18T00:25:58.227178+00:00
-- url     : https://prove2.me/theorems/07aca11c-b530-4019-8c84-ce5ea8c558ee
-- title:
--   The Lean 4 theorem `sqrtInvCoeff_abs_le_one` in the `ChapterHashimotoShiftInvert` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `sqrtInvCoeff_abs_le_one` in the `ChapterHashimotoShiftInvert` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterHashimotoShiftInvert.lean

-- Generated from ChapterHashimotoShiftInvert.lean — theorem BookProof.HashimotoShiftInvert.sqrtInvCoeff_abs_le_one
import Mathlib
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
open BookProof.HashimotoShiftInvert



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.YangMillsFriedrichsLimit
open BookProof.HermiteGalerkin
open Filter Topology

theorem BookProof.HashimotoShiftInvert.sqrtInvCoeff_abs_le_one (n : ℕ) : |sqrtInvCoeff n| ≤ 1 := by sorry
