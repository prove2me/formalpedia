-- Prove2me | Theorems.hex_13.hex_26.Thm_GlobalTheory_CompanionTheory_CxAvg_continuous_gamM
-- name    : GlobalTheory.CompanionTheory.CxAvg.continuous_gamM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:05:57.130101+00:00
-- url     : https://prove2.me/theorems/132670ea-4305-5a5f-ae94-4b972b65d9a7
-- title:
--   Cx Avg: continuous gam M
-- statement:
--   The Cx Avg construction uses the continuous gam M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableUnitary.lean#L196-L203

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
variable {n : ℕ}
local notation "KU" n => Matrix.unitaryGroup (Fin n) ℂ

theorem GlobalTheory.CompanionTheory.CxAvg.continuous_gamM : Continuous (gamM (n := n)) := by sorry
