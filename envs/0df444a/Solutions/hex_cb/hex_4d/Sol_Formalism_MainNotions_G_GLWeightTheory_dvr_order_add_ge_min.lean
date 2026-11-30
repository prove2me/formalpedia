-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.dvr_order_add_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:18.392838+00:00
-- url     : https://prove2.me/submissions/7b7ee633-0454-4132-84f5-78780804040e

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_ed.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_coe_addVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (dvrOrderNat a) (dvrOrderNat b) ≤ dvrOrderNat (a + b) := by
  have h := (IsDiscreteValuationRing.addVal O).map_add a b
  rw [← dvr_order_coe_addVal ha, ← dvr_order_coe_addVal hb, ← dvr_order_coe_addVal hab] at h
  rcases le_total (dvrOrderNat a) (dvrOrderNat b) with hle | hle
  · rw [min_eq_left (ENat.coe_le_coe.mpr hle)] at h
    rw [min_eq_left hle]
    exact ENat.coe_le_coe.mp h
  · rw [min_eq_right (ENat.coe_le_coe.mpr hle)] at h
    rw [min_eq_right hle]
    exact ENat.coe_le_coe.mp h
end Formalism.MainNotions.G.GLWeightTheory
