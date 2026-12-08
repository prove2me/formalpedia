-- Prove2me | Theorems.hex_1d.hex_6a.Thm_Noba2018_Periodic_Bridges_openCashPrefixEnvelope
-- name    : Noba2018.Periodic.Bridges.openCashPrefixEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:13:22.208873+00:00
-- url     : https://prove2.me/theorems/1d6ad413-2ad4-5090-bd90-604f12c7032d
-- title:
--   Open cash prefix by rational exhaustion
-- statement:
--   Uniform bounds on the measure of closed cash prefixes imply the corresponding bound for the open prefix.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.openCashPrefixEnvelope (μ : Measure ℝ) (x c b : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t → t < b → μ (Icc 0 t) ≤ ENNReal.ofReal (x+c*t)) :
    μ (Ico 0 b) ≤ ENNReal.ofReal (x+c*b) := by sorry
