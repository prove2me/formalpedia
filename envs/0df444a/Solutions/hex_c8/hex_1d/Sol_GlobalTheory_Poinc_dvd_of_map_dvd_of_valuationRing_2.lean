-- Prove2me | solution 2 for GlobalTheory.Poinc.dvd_of_map_dvd_of_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:35:08.155061+00:00
-- url     : https://prove2.me/submissions/f998c366-5fa3-4746-9c63-478582ec7a90

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominating
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc
theorem _root_.solution {V T : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing T] [IsDomain T] (ψ : V →+* T) (hψ : Function.Injective ψ) [IsLocalHom ψ] {a b : V}
    (ha : a ≠ 0) (h : ψ a ∣ ψ b) : a ∣ b := by
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond a b
  · exact ⟨c, hc.symm⟩
  · obtain ⟨d, hd⟩ := h
    have hψa : ψ a ≠ 0 := fun h0 => ha (hψ (by rw [h0, map_zero]))
    have h1 : ψ a * (d * ψ c) = ψ a * 1 := by
      rw [← mul_assoc, ← hd, ← map_mul, hc, mul_one]
    have hu : IsUnit (ψ c) := isUnit_iff_exists_inv'.mpr ⟨d, mul_left_cancel₀ hψa h1⟩
    obtain ⟨u, rfl⟩ := (isUnit_map_iff ψ c).mp hu
    exact ⟨↑u⁻¹, by rw [← hc, mul_assoc, Units.mul_inv, mul_one]⟩
