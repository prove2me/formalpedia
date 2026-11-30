-- Prove2me | Theorems.hex_14.hex_d3.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmtS
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.stmtS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:25.651192+00:00
-- url     : https://prove2.me/theorems/14d302d4-4679-57da-b95b-8a1a51602f03
-- title:
--   Theta Norms And Links: stmt S
-- statement:
--   The Theta Norms And Links construction uses the stmt S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L486-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L486-L493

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.stmtS (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : ScaledGeneratorsIntegral D X := by sorry
