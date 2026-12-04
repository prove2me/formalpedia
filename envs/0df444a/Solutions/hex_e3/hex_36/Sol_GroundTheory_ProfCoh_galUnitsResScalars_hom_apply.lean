-- Prove2me | solution 1 for GroundTheory.ProfCoh.galUnitsResScalars_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:49:13.872423+00:00
-- url     : https://prove2.me/submissions/39293c51-d6db-429e-8443-2305836c7163

import Mathlib
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : Additive Ωˣ) : (galUnitsResScalars F F' Ω).hom x = x :=
  rfl
end GroundTheory.ProfCoh
