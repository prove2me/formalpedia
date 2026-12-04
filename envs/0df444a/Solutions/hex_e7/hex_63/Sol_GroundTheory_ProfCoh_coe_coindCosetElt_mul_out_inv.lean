-- Prove2me | solution 1 for GroundTheory.ProfCoh.coe_coindCosetElt_mul_out_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:54:39.707773+00:00
-- url     : https://prove2.me/submissions/76b7f81b-c390-4494-ab12-0316b19008d1

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (B : Rep.{u} k U)
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : G) :
    (coindCosetElt U y : G) * ((QuotientGroup.mk y⁻¹ : G ⧸ U).out)⁻¹ = y := by
  change y * (QuotientGroup.mk y⁻¹ : G ⧸ U).out * ((QuotientGroup.mk y⁻¹ : G ⧸ U).out)⁻¹ = y
  rw [mul_inv_cancel_right]
end GroundTheory.ProfCoh
