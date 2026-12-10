-- Prove2me | Theorems.hex_08.hex_e5.Thm_GlobalTheory_MomTop_jetMoments
-- name    : GlobalTheory.MomTop.jetMoments
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:14:17.872509+00:00
-- url     : https://prove2.me/theorems/08e52e8c-e8cd-50c5-b176-f2469182a7e0
-- title:
--   Mom Top: jet Moments
-- statement:
--   The Mom Top construction uses the jet Moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KernelJetsLevelPlaceIntegralMoments.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KernelJetsLevelPlaceIntegralMoments.lean#L13-L16

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetMomentsOfUnitPeriod
import Definitions.hex_ec.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqAndAlg
import Definitions.hex_79.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeFactsAll
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitPeriodTranslatesMomentsFiniteStatement
import Definitions.hex_0e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomTop

theorem GlobalTheory.MomTop.jetMoments : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.JetMoments := by sorry
