-- Prove2me | Theorems.hex_16.hex_c5.Thm_GlobalTheory_IntertwinerFrame_exists_orthonormal_frame
-- name    : GlobalTheory.IntertwinerFrame.exists_orthonormal_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:11:13.475943+00:00
-- url     : https://prove2.me/theorems/16c585df-d121-5272-8cca-d603b8fe6f78
-- title:
--   Intertwiner Frame: exists orthonormal frame
-- statement:
--   The Intertwiner Frame construction uses the exists orthonormal frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicOrthogonalDecomposition.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicOrthogonalDecomposition.lean#L118-L138

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_23.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfAdjointEqAlgebraMapOfCommuteIrreducible
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDeStatement
import Definitions.hex_24.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicOrthogonalDecomposition
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IntertwinerFrame

theorem GlobalTheory.IntertwinerFrame.exists_orthonormal_frame : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ), IsDSData B d → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) → B.I.eHom B.σs B.μf B.fund B.R B.Re ≤ B.I.HomS B.σs B.μf B.fund B.R → ∃ T : Fin B.D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund), (∀ i, T i ∈ B.I.eHom B.σs B.μf B.fund B.R B.Re) ∧ (∀ i u, ‖T i u‖ = ‖u‖) ∧ (∀ i j, i ≠ j → ∀ u u', ⟪T i u, T j u'⟫_ℂ = 0) ∧ Submodule.span ℂ (Set.range T) = B.I.eHom B.σs B.μf B.fund B.R B.Re := by sorry
