-- Prove2me | Theorems.hex_36.hex_04.Thm_GlobalTheory_LatVal_periodEx_of_mainTheorem
-- name    : GlobalTheory.LatVal.periodEx_of_mainTheorem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:44.867254+00:00
-- url     : https://prove2.me/theorems/36044c73-5448-5054-81cd-7eded1a12c66
-- title:
--   Lat Val: period Ex of main Theorem
-- statement:
--   The Lat Val construction uses the period Ex of main Theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCm.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCm.lean#L81-L102

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_08.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousBijectiveAbelianizationOfAlgEquiStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleClassIdentityComponentIffArtinKernelStatement
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextensionStatement
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaRestrictFiniteAbelianUnramifiedEqOneStatement
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAtStatement
import Definitions.hex_53.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedIdeleEqLocalIdeleStatement
import Definitions.hex_30.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmCurveTorsionTransportSecondPeriodStatement
import Definitions.hex_88.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LatVal
open Neutral.B1

theorem GlobalTheory.LatVal.periodEx_of_mainTheorem : GlobalTheory.Published.EllipticMainTheoremCM → PeriodEx := by sorry
