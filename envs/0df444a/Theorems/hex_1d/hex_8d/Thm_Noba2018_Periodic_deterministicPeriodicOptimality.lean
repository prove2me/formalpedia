-- Prove2me | Theorems.hex_1d.hex_8d.Thm_Noba2018_Periodic_deterministicPeriodicOptimality
-- name    : Noba2018.Periodic.deterministicPeriodicOptimality
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:53:36.990775+00:00
-- url     : https://prove2.me/theorems/1d8d0ea8-d91c-523b-8686-6816ee6358ae
-- title:
--   Optimality of the zero barrier for positive deterministic drift
-- statement:
--   Compare every policy to the zero barrier in cumulative prefixes, then discount and integrate the comparison.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b1.hex_9e.Thm_Noba2018_Periodic_deterministicPeriodicGeometry
import Theorems.hex_96.hex_14.Thm_Noba2018_Periodic_deterministicPolicyPrefixBound
import Theorems.hex_ac.hex_3a.Thm_Noba2018_Periodic_discountedPrefixDominance

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.deterministicPeriodicOptimality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0) (r q x : ℝ)
    (hT : IsObservationClock L r T) (hq : 0 < q) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hPath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hAdm : IsPolicy L x T (barrierPayments L x 0 T)) :
    actualBarrier L q x 0 T = optimalValue L q x T := by sorry
