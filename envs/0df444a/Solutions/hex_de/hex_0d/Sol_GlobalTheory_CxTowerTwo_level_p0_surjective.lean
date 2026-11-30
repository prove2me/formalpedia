-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.level_p0_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:51.307128+00:00
-- url     : https://prove2.me/submissions/3c9953fd-4738-4a83-851a-6115d1d3fd26

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion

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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C]
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (K : Cx C) {P P' : ObjectProperty C} (h : P ≤ P') :
    Function.Surjective (lvl K h).p0 := by
  classical
  intro g
  refine ⟨fun T ↦ if hT : P T.obj then g ⟨T.obj, hT⟩ else 0, ?_⟩
  funext T
  show (if hT : P T.obj then g ⟨T.obj, hT⟩ else 0) = g T
  rw [dif_pos T.property]
end GlobalTheory.CxTowerTwo
