-- Prove2me | Theorems.hex_1b.hex_9e.Thm_Formalism_MainNotions_ThetaNormsAndLinks_offTypePrime_of
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.offTypePrime_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:45.923864+00:00
-- url     : https://prove2.me/theorems/1b9e7968-8ad8-50d1-8b78-f80ba9bffc81
-- title:
--   Theta Norms And Links: off Type Prime of
-- statement:
--   The Theta Norms And Links construction uses the off Type Prime of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L310-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L310-L312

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.offTypePrime_of {Xd : DivX D} (O : PDVN.ONObj D nch Xd) (h5 : GGEveryPlace D nch) (h6 : ShareEveryPlace D nch) (h6b : ShareRankEveryPlace D nch)
    (hL : LinkLatticesEveryPlace D O.X) (hL' : LinkLatticesEveryPlace D O.X') : PDVN.OffTypePrimeConditions O := by sorry
