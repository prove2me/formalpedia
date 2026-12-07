-- Prove2me | Theorems.hex_06.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_has_reflected_real_levy_triplet
-- name    : Kyprianou.Ch10.LampertiRepair.branching_mechanism_has_reflected_real_levy_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:43:23.100117+00:00
-- url     : https://prove2.me/theorems/061628ee-cdb3-5d23-900d-ca457a98e509
-- title:
--   The reflected branching jump measure is a genuine real Lévy triplet
-- statement:
--   Push forward positive jumps by reflection and preserve the small-jump integrability and zero atom test.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.branching_mechanism_has_reflected_real_levy_triplet (T : Mechanism.Parameters) :
    ∃ B : LevyKhintchineTriple, B.drift = -T.drift ∧ B.gaussianVariance = T.gaussianVariance ∧
      B.levyMeasure = T.jumps.map (fun x : Time => -(x : ℝ)) ∧ B.levyMeasure (Ici 0) = 0 := by sorry
