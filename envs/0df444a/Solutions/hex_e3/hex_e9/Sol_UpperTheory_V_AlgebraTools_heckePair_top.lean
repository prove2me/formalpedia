-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.heckePair_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:22.859215+00:00
-- url     : https://prove2.me/submissions/3fe907c4-ce51-410a-8ef4-0ef6d37311d9

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {A G M : Type} [CommRing A] [Group G] [AddCommGroup M] [Module A M]
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution : HeckePair (⊤ : Subgroup G) := fun _ =>
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  Set.toFinite _
end UpperTheory.V.AlgebraTools
