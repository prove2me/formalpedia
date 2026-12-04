-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodToCyclic_comp_cyclicToZMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:40:27.792086+00:00
-- url     : https://prove2.me/submissions/4be3128b-624f-4e33-9cd3-627e5cf89be7

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) (e : D ≃+ ZMod n)
  (htriv : ∀ (g : G) (d : D), D.ρ g d = d)
namespace GroundTheory.ProfCoh
theorem _root_.solution : zmodToCyclic D e htriv ≫ cyclicToZMod D e htriv = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => congrArg ULift.up (e.apply_symm_apply a.down)))
end GroundTheory.ProfCoh
