-- Prove2me | Theorems.hex_46.hex_aa.Thm_Kyprianou_Ch05_passageTriangleConstantMomentV1
-- name    : Kyprianou.Ch05.passageTriangleConstantMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:37.571543+00:00
-- url     : https://prove2.me/theorems/46aa3688-e648-5c1f-a485-69b4ad388cdc
-- title:
--   Constant test jump integral equals the positive first moment
-- statement:
--   Constant test jump integral equals the positive first moment
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.passageTriangleConstantMomentV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) =
      (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi).toReal := by sorry
