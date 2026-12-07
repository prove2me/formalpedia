-- Prove2me | solution 2 for ClassicalComplexWPT.evalL1PowerSeries_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:43:25.393593+00:00
-- url     : https://prove2.me/submissions/713b7a13-46dc-4f28-a8ff-09c776909a37

import Definitions.hex_c4.hex_6a.Def_ClassicalComplexWPT_L1PowerSeries
import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
import Definitions.hex_ea.hex_47.Def_ClassicalComplexWPT_NormalizedCoefficients
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
set_option autoImplicit true
open Finset
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
theorem solution (c : ℂ) (a : L1Sequence) (w : ℂ) :
    evalL1PowerSeries (c • a) w = c * evalL1PowerSeries a w := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
