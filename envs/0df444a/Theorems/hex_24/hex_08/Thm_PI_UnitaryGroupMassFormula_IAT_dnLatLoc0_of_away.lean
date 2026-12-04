-- Prove2me | Theorems.hex_24.hex_08.Thm_PI_UnitaryGroupMassFormula_IAT_dnLatLoc0_of_away
-- name    : PI.UnitaryGroupMassFormula.IAT.dnLatLoc0_of_away
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:19.538925+00:00
-- url     : https://prove2.me/theorems/2408cef0-55c6-5655-bc3f-0ce1a5efc971
-- title:
--   IAT: dn Lat Loc0 of away
-- statement:
--   The IAT construction uses the dn Lat Loc0 of away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/DnLatB.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/DnLatB.lean#L15-L32

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_59.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnLatKer
import Definitions.hex_81.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnIncInt0Of
import Definitions.hex_95.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnLatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.dnLatLoc0_of_away (T : Forms0 D u) (hA : AwayLat0 T) : DnLatLoc0 T := by sorry
