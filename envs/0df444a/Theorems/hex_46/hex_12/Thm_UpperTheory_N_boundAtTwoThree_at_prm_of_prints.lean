-- Prove2me | Theorems.hex_46.hex_12.Thm_UpperTheory_N_boundAtTwoThree_at_prm_of_prints
-- name    : UpperTheory.N.boundAtTwoThree_at_prm_of_prints
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:02:48.242767+00:00
-- url     : https://prove2.me/theorems/46120633-6d99-55a7-84d2-1093edc76cd9
-- title:
--   N: bound At Two Three at prm of prints
-- statement:
--   The N construction uses the bound At Two Three at prm of prints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ClosedOfAll.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ClosedOfAll.lean#L22-L24

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Definitions.hex_83.hex_5a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThree
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7d.hex_1c.Def_Development_AutomorphicArithmetic_ResidueCharacters_ClosedOfAll
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N

theorem UpperTheory.N.boundAtTwoThree_at_prm_of_prints (hP : Hypotheses₂) {hL : GlobalTheory.Published.LocalLanglandsGL} (p : GlobalTheory.Mem.Top.Bl.Prm hL) :
    GlobalTheory.Fc.RL.At p (fun Q L => GlobalTheory.Fc.R1.PredicateAtBundlePoints Q L fun 𝒞 => Closed 𝒞 fun Fm _ => BoundAtTwoAndThreeForFamily Fm) := by sorry
