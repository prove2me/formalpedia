-- Prove2me | Theorems.hex_03.hex_1f.Thm_Formalism_L2_AlgTh_etPower_of
-- name    : Formalism.L2.AlgTh.etPower_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:31:03.944949+00:00
-- url     : https://prove2.me/theorems/031fe2eb-5c02-5466-884a-9f375d90763f
-- title:
--   Alg Th: et Power of
-- statement:
--   The Alg Th construction uses the et Power of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtPower.lean#L119-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtPower.lean#L119-L162

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_48.hex_bb.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.E EtPowerP
open Classical

theorem Formalism.L2.AlgTh.etPower_of (h : UnitKerInt) : EtPower := by sorry
