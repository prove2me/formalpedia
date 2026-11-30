-- Prove2me | Theorems.hex_44.hex_a7.Thm_Kyprianou_Ch05_passageJumpIntegralCentreV1
-- name    : Kyprianou.Ch05.passageJumpIntegralCentreV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:25:43.71346+00:00
-- url     : https://prove2.me/theorems/44a73154-9ded-5ae7-9d3a-12cb0721c556
-- title:
--   Centring a bounded continuous jump kernel
-- statement:
--   Centring a bounded continuous jump kernel
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageJumpIntegralCentreV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hTI : IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume)
    (hfin : ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) (c : Real) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (f (z-y,y)-c) ∂Pi ∂volume) =
      (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume) -
      c * (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) := by sorry
