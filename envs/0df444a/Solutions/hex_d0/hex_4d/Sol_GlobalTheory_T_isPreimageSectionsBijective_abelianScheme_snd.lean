-- Prove2me | solution 1 for GlobalTheory.T.isPreimageSectionsBijective_abelianScheme_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:30.527392+00:00
-- url     : https://prove2.me/submissions/69917227-48f4-4434-874a-c99eacd46ae0

import Mathlib
import Definitions.hex_e7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimageSectionsBijectiveAbelianSchemeSnd
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_9d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimageSectionsBijectiveAbelianSchemeSndStatement
import Theorems.hex_70.hex_76.Thm_GlobalTheory_PicGlue_fnBij_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A T : Over S) [GrpObj A], IsAbelianScheme A → FnBij (snd A T).left := by
  first | exact @GlobalTheory.PicGlue.fnBij_snd | exact GlobalTheory.PicGlue.fnBij_snd | (intros; apply GlobalTheory.PicGlue.fnBij_snd <;> assumption)
end _root_.GlobalTheory.T
