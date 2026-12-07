-- Prove2me | Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
-- name    : Kyprianou.Ch10.Grey.joint_population_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:38:49.274472+00:00
-- url     : https://prove2.me/theorems/43d99e29-7d29-58b4-8fb0-d7c16eb613b4
-- title:
--   A jointly measurable population version agrees simultaneously at all times
-- statement:
--   Take the measurable limsup of dyadic right samples, which equal the original right limits on the common càdlàg event under every starting law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.joint_population_version {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y) :
    ∃ H : Time × Ω → Mass, Measurable H ∧
      ∀ x : Time, ∀ᵐ w ∂Y.law x, ∀ s : Time, H (s,w) = Y.process s w := by sorry
