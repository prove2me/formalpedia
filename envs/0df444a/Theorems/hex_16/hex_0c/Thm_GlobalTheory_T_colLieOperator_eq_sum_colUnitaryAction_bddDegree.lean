-- Prove2me | Theorems.hex_16.hex_0c.Thm_GlobalTheory_T_colLieOperator_eq_sum_colUnitaryAction_bddDegree
-- name    : GlobalTheory.T.colLieOperator_eq_sum_colUnitaryAction_bddDegree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:25:43.947047+00:00
-- url     : https://prove2.me/theorems/160cfaac-ed57-5518-8b11-2aa46c4c9458
-- title:
--   T: col Lie Operator eq sum col Unitary Action bdd Degree
-- statement:
--   The T construction uses the col Lie Operator eq sum col Unitary Action bdd Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegreeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegreeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_4d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.colLieOperator_eq_sum_colUnitaryAction_bddDegree : ∀ (ι : Type) [Fintype ι] (m n d : ℕ) (τ : ι) (k l : Fin n), ∃ (s : Finset (Matrix.unitaryGroup (Fin n) ℂ)) (c : Matrix.unitaryGroup (Fin n) ℂ → ℂ), ∀ P : Pol ι m n, P.totalDegree ≤ d → ∑ g ∈ s, c g • colSub m τ g P = colLie m τ k l P := by sorry
