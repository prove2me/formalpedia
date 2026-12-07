-- Prove2me | Theorems.hex_1f.hex_96.Thm_Kyprianou_Ch10_Grey_immigration_cumulant_continuous_at_zero
-- name    : Kyprianou.Ch10.Grey.immigration_cumulant_continuous_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:02:36.061539+00:00
-- url     : https://prove2.me/theorems/1f968a0a-6a53-5875-be2c-79b4afbd2626
-- title:
--   The immigration cumulant is continuous at zero
-- statement:
--   Bound small-parameter immigration jumps by the integrable first-order truncation and apply dominated convergence.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.immigration_cumulant_continuous_at_zero (I : Immigration.Parameters) :
    ContinuousAt (Immigration.phi I) 0 := by sorry
