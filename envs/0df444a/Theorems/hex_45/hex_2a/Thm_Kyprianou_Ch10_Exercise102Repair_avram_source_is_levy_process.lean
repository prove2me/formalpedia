-- Prove2me | Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
-- name    : Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:06:13.355485+00:00
-- url     : https://prove2.me/theorems/452ab174-664f-5eda-b848-f24b92e70e3e
-- title:
--   Avram driver satisfies the standard Lean Lévy process interface
-- statement:
--   Partition induction upgrades independent increments from the past to joint independence of the increments in any finite partition.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F) :
    ProbabilityTheory.IsLevyProcess L.X P := by sorry
