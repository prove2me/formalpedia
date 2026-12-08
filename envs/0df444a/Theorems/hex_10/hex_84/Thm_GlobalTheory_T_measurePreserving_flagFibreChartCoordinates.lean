-- Prove2me | Theorems.hex_10.hex_84.Thm_GlobalTheory_T_measurePreserving_flagFibreChartCoordinates
-- name    : GlobalTheory.T.measurePreserving_flagFibreChartCoordinates
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:40:15.995474+00:00
-- url     : https://prove2.me/theorems/10840bf7-6282-56af-b483-43bab7fff17b
-- title:
--   T: measure Preserving flag Fibre Chart Coordinates
-- statement:
--   The T construction uses the measure Preserving flag Fibre Chart Coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingFlagFibreChartCoordinatesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingFlagFibreChartCoordinatesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinates
import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_67.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurePreserving_flagFibreChartCoordinates : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Tau : Type) [Fintype Tau] (κ : Tau ≃ X.Ψ), MeasurePreserving (coords X κ) volume volume := by sorry
