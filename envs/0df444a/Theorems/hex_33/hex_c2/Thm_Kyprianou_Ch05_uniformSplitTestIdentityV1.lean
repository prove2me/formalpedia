-- Prove2me | Theorems.hex_33.hex_c2.Thm_Kyprianou_Ch05_uniformSplitTestIdentityV1
-- name    : Kyprianou.Ch05.uniformSplitTestIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:36.114799+00:00
-- url     : https://prove2.me/theorems/33c2cd33-7e47-42e2-938b-b0d8e11ed9e8
-- title:
--   Uniform split average has the same bounded test expectation as the limiting pair
-- statement:
--   Uniform split average has the same bounded test expectation as the limiting pair
-- source:
--   Kyprianou (2006), Exercise 5.3, test expectation identity.

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch05
open scoped BoundedContinuousFunction

theorem Kyprianou.Ch05.uniformSplitTestIdentityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (V W Z : Omega → Real)
    (Pi : Measure Real) [SigmaFinite Pi]
    (d mu : Real)
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (hPair : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      (∫ w, f (V w,W w) ∂P) = d / mu * f (0,0) +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume))
    (hJump : ∀ g : Real → Real, Continuous g →
      (∃ M : Real, 0 ≤ M ∧ ∀ z, |g z| ≤ M) →
      (∫ w, g (Z w) ∂P) = d / mu * g 0 +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, g z ∂Pi ∂volume))
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ w, f (V w,W w) ∂P) =
      ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P := by sorry
