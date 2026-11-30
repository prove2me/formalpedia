-- Prove2me | solution 1 for GroundTheory.ProfCoh.evalCharQZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:13.74713+00:00
-- url     : https://prove2.me/submissions/dbf07de6-73d0-4ad7-972e-781aaf5eea78

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified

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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
variable {G : Type} [Group G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (σ : G) (χ : Additive G →+ AddCircle (1 : ℚ)) :
    evalCharQZ σ χ = QZ.toAddCircle.symm (χ (Additive.ofMul σ)) :=
  rfl
end GroundTheory.ProfCoh
