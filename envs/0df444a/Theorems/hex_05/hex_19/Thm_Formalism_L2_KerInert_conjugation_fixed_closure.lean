-- Prove2me | Theorems.hex_05.hex_19.Thm_Formalism_L2_KerInert_conjugation_fixed_closure
-- name    : Formalism.L2.KerInert.conjugation_fixed_closure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:17.367606+00:00
-- url     : https://prove2.me/theorems/051916b6-d852-5ec5-9d78-b136f720191e
-- title:
--   Ker Inert: conjugation fixed closure
-- statement:
--   The Ker Inert construction uses the conjugation fixed closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConjugationFixedClosure.lean#L64-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConjugationFixedClosure.lean#L64-L148

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
import Definitions.hex_75.hex_f7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConjugationFixedClosure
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)

theorem Formalism.L2.KerInert.conjugation_fixed_closure : FixConj := by sorry
