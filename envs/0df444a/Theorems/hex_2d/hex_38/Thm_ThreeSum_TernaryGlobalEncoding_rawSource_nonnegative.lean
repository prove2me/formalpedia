-- Prove2me | Theorems.hex_2d.hex_38.Thm_ThreeSum_TernaryGlobalEncoding_rawSource_nonnegative
-- name    : ThreeSum.TernaryGlobalEncoding.rawSource_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:03:35.98781+00:00
-- url     : https://prove2.me/theorems/2d38545e-2568-4b74-b577-afb260618668
-- title:
--   Ternary Global Encoding: raw Source nonnegative
-- statement:
--   The Ternary Global Encoding construction uses the raw Source nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryGlobalEncoding.lean#L173-L176
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryGlobalEncoding.lean#L173-L176

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Definitions.hex_3a.hex_6d.Def_Submission_ThreeSum_Radix
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
import Definitions.hex_b5.hex_47.Def_Submission_ThreeSum_TernaryGlobalEncoding
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryGlobalEncoding
open Finset TernaryJointType TernaryCoverLocal TernaryCoverHashes
open scoped BigOperators
variable {L p : ℕ} [Fact p.Prime] {α π : DigitType}
variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]
variable (maps : I → Coordinate (Fin L) → ZMod p) (occ : Ω → I)
  (edge : Ω → LocalEdge L α π)

theorem ThreeSum.TernaryGlobalEncoding.rawSource_nonnegative (w : Coordinate (Fin L) → ZMod p) (tag : Bool) (a : TritWord L) :
    0 ≤ rawSource w tag a := by sorry
