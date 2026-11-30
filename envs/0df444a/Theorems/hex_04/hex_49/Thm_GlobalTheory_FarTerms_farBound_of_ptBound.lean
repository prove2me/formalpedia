-- Prove2me | Theorems.hex_04.hex_49.Thm_GlobalTheory_FarTerms_farBound_of_ptBound
-- name    : GlobalTheory.FarTerms.farBound_of_ptBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:24:29.367184+00:00
-- url     : https://prove2.me/theorems/044906c1-0a42-4803-814d-9b51f938a2c2
-- title:
--   Far Terms: far Bound of pt Bound
-- statement:
--   The Far Terms construction uses the far Bound of pt Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SummableOfSupport.lean#L42-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SummableOfSupport.lean#L42-L124

import Mathlib
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ce.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermsLatticeBound
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_AutomorphicBallCount
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutBallCount
import Definitions.hex_e0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDyadicShellIndex
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SummableOfSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset Formalism.MainNotions.S GlobalTheory.Count
open GlobalTheory GlobalTheory.FarTerms

theorem GlobalTheory.FarTerms.farBound_of_ptBound : GlobalTheory.Deep.PtBound → GlobalTheory.Deep.FarBound := by sorry
