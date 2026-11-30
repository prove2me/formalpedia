-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.isEmpty_ringPG_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:10:08.946237+00:00
-- url     : https://prove2.me/submissions/fd38e1e3-89e5-4212-95d9-13dbe378b88f

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : IsEmpty (RingPG k 0) := by
  refine ⟨fun R => ?_⟩
  obtain ⟨u, hu⟩ := R.φ_v
  rw [pow_zero, mul_one] at hu
  have hc0 : PowerSeries.constantCoeff (u : k⟦X⟧) ≠ 0 :=
    (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
  have ha : IsUnit (PowerSeries.X - PowerSeries.C (PowerSeries.constantCoeff (u : k⟦X⟧)) : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using hc0
  obtain ⟨w, hw⟩ := ha
  obtain ⟨b, hb⟩ := R.φ_int ((w⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)
  have h1 : R.φ ((PowerSeries.X - PowerSeries.C (PowerSeries.constantCoeff (u : k⟦X⟧)) : k⟦X⟧) : k⸨X⸩)
      = (((u : k⟦X⟧) - PowerSeries.C (PowerSeries.constantCoeff (u : k⟦X⟧)) : k⟦X⟧) : k⸨X⸩) := by
    simp only [map_sub, ← vv_eq, hu, HahnSeries.ofPowerSeries_C, ← algebraMap_eq, AlgHom.commutes]
  have h2 : R.φ ((PowerSeries.X - PowerSeries.C (PowerSeries.constantCoeff (u : k⟦X⟧)) : k⟦X⟧) : k⸨X⸩)
      * R.φ ((((w⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) : k⸨X⸩) = 1 := by
    rw [← map_mul, ← map_mul, ← hw, Units.mul_inv, map_one, map_one]
  rw [h1, hb, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ k)] at h2
  have h3 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h2)
  simp at h3
end GlobalTheory.PhiGam.Model
