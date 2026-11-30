-- Prove2me | Theorems.hex_3d.hex_72.Thm_ALCS_norm_toLp_le_of_eLpNorm_le
-- name    : ALCS.norm_toLp_le_of_eLpNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:57:17.571381+00:00
-- url     : https://prove2.me/theorems/3d72650c-cf27-5066-92d5-b095eb5707ae
-- title:
--   ALCS: norm to Lp le of e Lp Norm le
-- statement:
--   An element of `L^p` defined from a raw function has norm at most `‖u‖` as soon as
--   the `eLpNorm` of the raw function is at most that of `u`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L136-L139
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L136-L139

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}

theorem ALCS.norm_toLp_le_of_eLpNorm_le {f : ℝ → U} (hf : MemLp f p muPlus) (u : Lp U p muPlus)
    (h : eLpNorm f p muPlus ≤ eLpNorm (⇑u) p muPlus) : ‖hf.toLp f‖ ≤ ‖u‖ := by sorry
