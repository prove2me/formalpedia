-- Prove2me | Theorems.hex_2b.hex_51.Thm_Formalism_MainNotions_J_xn_le_Xpp
-- name    : Formalism.MainNotions.J.xn_le_Xpp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:26.154055+00:00
-- url     : https://prove2.me/theorems/2b51ced4-bb08-548b-9e25-48d0a66191ab
-- title:
--   J: xn le Xpp
-- statement:
--   The J construction uses the xn le Xpp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L521-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L521-L527

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.xn_le_Xpp (s : Scale) (R : Ranks) : s.x * R.n ≤ s.X'' R.n := by sorry
