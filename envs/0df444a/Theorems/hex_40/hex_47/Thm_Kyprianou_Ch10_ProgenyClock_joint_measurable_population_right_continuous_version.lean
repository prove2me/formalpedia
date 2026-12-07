-- Prove2me | Theorems.hex_40.hex_47.Thm_Kyprianou_Ch10_ProgenyClock_joint_measurable_population_right_continuous_version
-- name    : Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:53:08.206412+00:00
-- url     : https://prove2.me/theorems/40479c9f-1ae7-562a-90a0-a984d8cfc628
-- title:
--   An actual càdlàg population has a jointly measurable version
-- statement:
--   Take limsup along dyadic right ceilings, which recovers every coordinate simultaneously on right-continuous paths.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ H : ℝ × Ω → Mass, Measurable H ∧
      ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w := by
  sorry
