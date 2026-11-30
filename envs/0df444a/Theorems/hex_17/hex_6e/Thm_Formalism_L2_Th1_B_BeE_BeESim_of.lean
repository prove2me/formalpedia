-- Prove2me | Theorems.hex_17.hex_6e.Thm_Formalism_L2_Th1_B_BeE_BeESim_of
-- name    : Formalism.L2.Th1.B.BeE.BeESim_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:17:48.335152+00:00
-- url     : https://prove2.me/theorems/176ed77d-ee49-53d6-a988-c8a9cae910cf
-- title:
--   Be E: Be ESim of
-- statement:
--   The Be E construction uses the Be ESim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/CocycleDiffExpEquiv.lean#L78-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/CocycleDiffExpEquiv.lean#L78-L138

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_5a.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CocycleDiffExpEquiv
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
import Theorems.hex_08.hex_fc.Thm_Formalism_InvariantFactorPaths_G7_equivalence_rules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.BeE
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 in3 swap2 DivAB equivalence_rules)
open Formalism.G.LogP (hs2 hs3 subst2_subst psubst_subst)

theorem Formalism.L2.Th1.B.BeE.BeESim_of (hG : GCob) (hL : LDiv) : BeESim := by sorry
