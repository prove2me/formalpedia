-- Prove2me | Theorems.hex_2d.hex_41.Thm_Formalism_MainNotions_ThetaNormsAndLinks_gg_of_everyPlace
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.gg_of_everyPlace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:46.504795+00:00
-- url     : https://prove2.me/theorems/2d417f03-26a1-53e3-ba7c-86138676d59d
-- title:
--   Theta Norms And Links: gg of every Place
-- statement:
--   The Theta Norms And Links construction uses the gg of every Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L306-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L306-L306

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.gg_of_everyPlace (C : NChoice D) (h : GGEveryPlace D C) : Conclusion5 D C := by sorry
