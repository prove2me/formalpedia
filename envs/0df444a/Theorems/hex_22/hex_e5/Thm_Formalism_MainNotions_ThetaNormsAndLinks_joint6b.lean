-- Prove2me | Theorems.hex_22.hex_e5.Thm_Formalism_MainNotions_ThetaNormsAndLinks_joint6b
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.joint6b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:24.112897+00:00
-- url     : https://prove2.me/theorems/22e59f01-99c0-51ea-8bc6-f212bdfe9778
-- title:
--   Theta Norms And Links: joint6b
-- statement:
--   The Theta Norms And Links construction uses the joint6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L301-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L301-L301

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)

theorem Formalism.MainNotions.ThetaNormsAndLinks.joint6b : ShareLatticeRanks D nch = LiftErrorLocal.TorsionSectionsReflex D nch := by sorry
