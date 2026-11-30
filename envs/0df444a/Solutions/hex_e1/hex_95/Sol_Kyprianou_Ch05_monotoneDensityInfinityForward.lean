-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityInfinityForward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:18.501269+00:00
-- url     : https://prove2.me/submissions/ab36d16e-c866-4331-ba81-7ce0f4739c56

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_59.hex_0b.Thm_Kyprianou_Ch05_monotoneDensityForwardFilter
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) →
    Tendsto (fun x : Real => u x / (x ^ (rho - 1) * L x / Real.Gamma rho)) atTop (nhds 1) := by
  intro h
  apply monotoneDensityForwardFilter U u L rho atTop (eventually_gt_atTop 0)
    hL.1 hRho hDensity hNonnegative hLocallyFinite
  · intro a ha
    exact tendsto_id.const_mul_atTop ha
  · intro a ha
    simpa using hL.2 a ha
  · intro a b ha ha1 hb
    obtain ⟨c,hc⟩ := hEventuallyMonotone
    have he : ∀ᶠ x : Real in atTop, c ≤ a*x :=
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop c)
    filter_upwards [he] with x hx
    have hsub : Icc (a*x) (b*x) ⊆ Ici c := fun _ hz => hx.trans hz.1
    exact hc.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  · exact h
