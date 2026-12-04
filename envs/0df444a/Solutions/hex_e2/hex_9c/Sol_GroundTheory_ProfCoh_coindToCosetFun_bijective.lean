-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindToCosetFun_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:14:16.38348+00:00
-- url     : https://prove2.me/submissions/eb0367f6-734e-41f9-aec1-8f25e15fd1f9

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
import Theorems.hex_b2.hex_ce.Thm_GroundTheory_ProfCoh_coindCosetElt_out_inv
import Theorems.hex_e7.hex_63.Thm_GroundTheory_ProfCoh_coe_coindCosetElt_mul_out_inv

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
theorem _root_.solution : Function.Bijective (coindToCosetFun U B) := by
  refine Function.bijective_iff_has_inverse.2 ⟨coindOfCosetFun U B, fun f => ?_, fun φ => ?_⟩
  · apply Subtype.ext
    funext y
    change B.ρ (coindCosetElt U y) (f.1 ((QuotientGroup.mk y⁻¹ : G ⧸ U).out)⁻¹) = f.1 y
    have h := f.2 (coindCosetElt U y) ((QuotientGroup.mk y⁻¹ : G ⧸ U).out)⁻¹
    change f.1 ((coindCosetElt U y : G) * ((QuotientGroup.mk y⁻¹ : G ⧸ U).out)⁻¹) = _ at h
    rw [← h, coe_coindCosetElt_mul_out_inv]
  · funext c
    change B.ρ (coindCosetElt U c.out⁻¹) (φ (QuotientGroup.mk c.out⁻¹⁻¹)) = φ c
    rw [coindCosetElt_out_inv, inv_inv, QuotientGroup.out_eq', map_one, Module.End.one_apply]
end GroundTheory.ProfCoh
