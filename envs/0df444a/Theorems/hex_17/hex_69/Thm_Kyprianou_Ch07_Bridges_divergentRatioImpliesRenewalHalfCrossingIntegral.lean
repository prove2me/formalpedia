-- Prove2me | Theorems.hex_17.hex_69.Thm_Kyprianou_Ch07_Bridges_divergentRatioImpliesRenewalHalfCrossingIntegral
-- name    : Kyprianou.Ch07.Bridges.divergentRatioImpliesRenewalHalfCrossingIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:58:54.383973+00:00
-- url     : https://prove2.me/theorems/1769cb7a-15be-540d-bea9-4f2922084182
-- title:
--   Divergent ratio test implies divergent half-level renewal crossing integral
-- statement:
--   At positive x, the renewal lower bound at x/2 and monotonicity of the truncated mean imply U(x/2) is at least one half times x/m(x). Integrating and using the infinite ratio integral proves divergence of the renewal crossing integral.
-- source:
--   Erickson (1973), Corollary 4 and Lemma 3.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.divergentRatioImpliesRenewalHalfCrossingIntegral (F : Measure Real) (m U : Real → ENNReal)
    (hm : Monotone m) (hFin : ∀ x, 0 < x → m x < ⊤)
    (hPos : ∀ x, 0 < x → 0 < m x)
    (hLower : ∀ x, 0 < x → ENNReal.ofReal x ≤ m x*U x)
    (hD : (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x/m x ∂F)=⊤) :
    (∫⁻ x in Ioi (0:Real),U (x/2) ∂F)=⊤ := by
  sorry
