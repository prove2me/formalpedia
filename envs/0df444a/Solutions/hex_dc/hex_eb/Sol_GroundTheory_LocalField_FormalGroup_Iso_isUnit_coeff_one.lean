-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Iso.isUnit_coeff_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:44.055907+00:00
-- url     : https://prove2.me/submissions/2be6ae14-2e04-4798-8d3f-1b5f2f834bb3

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Iso
namespace GroundTheory.LocalField.FormalGroup.Iso
theorem _root_.solution (e : Iso F G) : IsUnit (PowerSeries.coeff 1 e.hom.toPowerSeries) := by
  have h := congrArg (fun f : Hom G G => PowerSeries.coeff 1 f.toPowerSeries) e.hom_comp_inv
  simp only [Hom.coeff_one_comp, Hom.coeff_one_id] at h
  exact IsUnit.of_mul_eq_one _ h
end GroundTheory.LocalField.FormalGroup.Iso
