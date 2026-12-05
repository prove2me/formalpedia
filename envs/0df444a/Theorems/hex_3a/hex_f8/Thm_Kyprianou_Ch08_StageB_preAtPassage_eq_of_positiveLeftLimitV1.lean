-- Prove2me | Theorems.hex_3a.hex_f8.Thm_Kyprianou_Ch08_StageB_preAtPassage_eq_of_positiveLeftLimitV1
-- name    : Kyprianou.Ch08.StageB.preAtPassage_eq_of_positiveLeftLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:44.501383+00:00
-- url     : https://prove2.me/theorems/3af8944c-fb18-5e95-9b91-3980d989da02
-- title:
--   Pre At Passage_eq_of_positive Left Limit
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.preAtPassage_eq_of_positiveLeftLimitV1 {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (w : Ω) (t : ℝ≥0) (v : ℝ)
    (hL : IsLeftLimit Y t w v) :
    preAtPassage Y (t : WithTop ℝ≥0) w = v := by sorry
