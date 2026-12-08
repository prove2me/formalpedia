-- Prove2me | Theorems.hex_19.hex_d9.Thm_Formalism_L2_KerInert_JetsModel_epsilon_unit
-- name    : Formalism.L2.KerInert.JetsModel.epsilon_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:02:16.993481+00:00
-- url     : https://prove2.me/theorems/19d95e64-fed7-5bd7-bf23-d3b91a5fcc78
-- title:
--   Jets Model: epsilon unit
-- statement:
--   The Jets Model construction uses the epsilon unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L48-L58

import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetsModel
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.L2.KerInert.JetsModel.epsilon_unit : VariableChangeUnitIntegralAtInertPrimes := by sorry
