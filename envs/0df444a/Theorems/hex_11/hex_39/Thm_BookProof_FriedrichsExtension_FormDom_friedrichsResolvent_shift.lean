-- Prove2me | Theorems.hex_11.hex_39.Thm_BookProof_FriedrichsExtension_FormDom_friedrichsResolvent_shift
-- name    : BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_shift
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-03T07:54:24.347925+00:00
-- url     : https://prove2.me/theorems/11398b61-1a27-46d0-893b-8631b2977ec0
-- title:
--   The Lean 4 theorem `friedrichsResolvent_shift` in the `ChapterFriedrichsExtension` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `friedrichsResolvent_shift` in the `ChapterFriedrichsExtension` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterFriedrichsExtension.lean

-- Generated from ChapterFriedrichsExtension.lean — theorem BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_shift
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.QgOuterFockFL
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [CompleteSpace F]



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open scoped InnerProductSpace ENNReal lp

theorem BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_shift (P : PosSymOp F) (x : P.dom) :
    friedrichsResolvent P ((x : F) + P.op x) = (x : F) := by sorry
