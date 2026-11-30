-- Prove2me | Theorems.hex_48.hex_5e.Thm_BookProof_SirkSingleTime_isShiftInvertC_neg_resCLM_shift
-- name    : BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-31T12:36:45.348001+00:00
-- url     : https://prove2.me/theorems/485ed112-a96a-47ef-b498-87c3222f3b94
-- title:
--   `BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift` (T : UnboundedSelfAdjoint E) {l : ℝ} (hl : l ≠ 0) : IsShiftInvertC T.op (((l : ℝ) : ℂ) * Complex.I) (-(T.resCLM l))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSirkSingleTimeShift`.
--
--   `BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift` (T : UnboundedSelfAdjoint E) {l : ℝ} (hl : l ≠ 0) : IsShiftInvertC T.op (((l : ℝ) : ℂ) * Complex.I) (-(T.resCLM l))
--
--   Formalization note: Lean 4 identifier `BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift`.

-- Generated from ChapterSirkSingleTimeShift.lean — theorem BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HashimotoShiftInvert
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup
open BookProof.SirkSingleTime


open scoped InnerProductSpace


open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.HashimotoShiftInvert

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {T : UnboundedSelfAdjoint E} {S : ℕ → UnboundedSelfAdjoint E}

theorem BookProof.SirkSingleTime.isShiftInvertC_neg_resCLM_shift (T : UnboundedSelfAdjoint E) {l : ℝ} (hl : l ≠ 0) :
    IsShiftInvertC T.op (((l : ℝ) : ℂ) * Complex.I) (-(T.resCLM l)) := by sorry
