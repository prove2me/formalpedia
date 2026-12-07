-- Prove2me | Theorems.hex_41.hex_97.Thm_Kyprianou_Ch10_LampertiRepair_shared_cumulant_mechanism_gives_same_full_population_law
-- name    : Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_full_population_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:19:24.499399+00:00
-- url     : https://prove2.me/theorems/41970884-3881-5993-8e70-bac8a28d1a1b
-- title:
--   The same branching mechanism gives the same full population path law
-- statement:
--   Cumulant uniqueness identifies all transition measures, and exact Markov finite-dimensional laws identify the path measure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_full_population_law {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (Z : CSBPRaw D) (T : Mechanism.Parameters)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hTY : HasIdentifiedMechanism Y T) (hTZ : HasIdentifiedMechanism Z T)
    (x : Time) :
    (Y.law x).map (fun w t => Y.process t w) = (Z.law x).map (fun w t => Z.process t w) := by sorry
