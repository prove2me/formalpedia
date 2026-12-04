-- Prove2me | solution 1 for GlobalTheory.ProperCurve.valuation_div_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:31:56.192886+00:00
-- url     : https://prove2.me/submissions/11177c8b-bd47-45c3-baad-56a2f93bf30a

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
namespace GlobalTheory.ProperCurve
theorem _root_.solution {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {c : K}
    (h : v c ≠ 1) : v (c / (1 + c ^ 2)) < 1 := by
  rw [map_div₀]
  rcases h.lt_or_gt with h | h
  · rw [v.map_one_add_of_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le h two_ne_zero), div_one]
    exact h
  · have h0 : 0 < v c := zero_lt_one.trans h
    rw [v.map_add_eq_of_lt_right (by rw [map_pow, map_one]; exact one_lt_pow₀ h two_ne_zero),
      map_pow, div_lt_one₀ (pow_pos h0 2), sq]
    exact lt_mul_of_one_lt_left h0 h
end GlobalTheory.ProperCurve
