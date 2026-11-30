-- Prove2me | Theorems.hex_29.hex_e2.Thm_GlobalTheory_EvalBound_tens_mem_VP
-- name    : GlobalTheory.EvalBound.tens_mem_VP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:47:49.334823+00:00
-- url     : https://prove2.me/theorems/29e24fe6-8c5e-5748-9eaa-e6bd6303abc8
-- title:
--   Eval Bound: tens mem VP
-- statement:
--   The Eval Bound construction uses the tens mem VP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousRepBoundedEvaluationRows.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousRepBoundedEvaluationRows.lean#L14-L16

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingEntriesInf
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsOpIntIntegrable
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2Statement
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepBoundedEvaluationRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.EvalBound

theorem GlobalTheory.EvalBound.tens_mem_VP (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (hB : IsDSData B d) :
    B.tens B.w ∈ VP B 0 := by sorry
