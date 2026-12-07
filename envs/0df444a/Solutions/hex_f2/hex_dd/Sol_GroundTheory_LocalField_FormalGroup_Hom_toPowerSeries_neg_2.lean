-- Prove2me | solution 2 for GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:49.700469+00:00
-- url     : https://prove2.me/submissions/3dde2ee9-a587-4b39-a93f-65179a850ca2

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
open GroundTheory.LocalField.FormalGroup.Hom
variable [G.IsComm]
theorem solution (f : Hom F G) :
    (-f).toPowerSeries = PowerSeries.subst f.toPowerSeries (inv G) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
