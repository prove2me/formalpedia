-- Prove2me | Theorems.hex_35.hex_e4.Thm_Formalism_MainNotions_J_log_g_le
-- name    : Formalism.MainNotions.J.log_g_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:48.936727+00:00
-- url     : https://prove2.me/theorems/35e4a58b-2816-51f3-9c6e-e0e12e156e8a
-- title:
--   J: log g le
-- statement:
--   The J construction uses the log g le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L544-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L544-L555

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
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.log_g_le (hG : SizeG L) (i : Fin 2) : Real.log (D.host.g i : ℝ) ≤ L.sc.X'' D.R.n := by sorry
