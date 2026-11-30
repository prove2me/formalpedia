-- Prove2me | Theorems.hex_28.hex_ad.Thm_GlobalTheory_AutBall_autBallCount
-- name    : GlobalTheory.AutBall.autBallCount
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:25.576879+00:00
-- url     : https://prove2.me/theorems/28ad9a08-b808-5591-8243-89c1f7bd7a8a
-- title:
--   Aut Ball: aut Ball Count
-- statement:
--   The Aut Ball construction uses the aut Ball Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutBallCount.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutBallCount.lean#L28-L48

import Mathlib
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_AutomorphicBallCount
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutBallCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open GlobalTheory GlobalTheory.AutBall

theorem GlobalTheory.AutBall.autBallCount : GlobalTheory.IndefiniteRowSideFullHecke.AutomorphicBallCount.AutBallCount := by sorry
