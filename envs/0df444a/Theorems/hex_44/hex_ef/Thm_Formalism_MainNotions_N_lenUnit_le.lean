-- Prove2me | Theorems.hex_44.hex_ef.Thm_Formalism_MainNotions_N_lenUnit_le
-- name    : Formalism.MainNotions.N.lenUnit_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:19.753852+00:00
-- url     : https://prove2.me/theorems/44ef94d7-2d8f-5cd1-80d8-0c54ddb4857d
-- title:
--   N: len Unit le
-- statement:
--   The N construction uses the len Unit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JointCondH0W.lean#L83-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JointCondH0W.lean#L83-L105

import Definitions.hex_cd.hex_03.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_InvariantsConstantConditions
import Definitions.hex_41.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTame
import Definitions.hex_31.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ColumnH0Lengths
import Definitions.hex_eb.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointCondH0W
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.lenUnit_le {O : Type} [CommRing O] (l : ℕ) (M : Type) [AddCommGroup M] [Module O M] (n c : ℕ)
    (h : Module.length O M ≤ (n : ℕ∞) * (c : ℕ∞) * Module.length O (O ⧸ Ideal.span {(l : O)})) :
    (lenUnit (O := O) l M : ℝ) ≤ (n : ℝ) * (c : ℝ) := by sorry
