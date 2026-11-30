-- Prove2me | Theorems.hex_02.hex_7f.Thm_GlobalTheory_Published_discreteSeriesClassification_iff
-- name    : GlobalTheory.Published.discreteSeriesClassification_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:25:44.069324+00:00
-- url     : https://prove2.me/theorems/027f113f-d2a7-4fdf-9df6-d62cfe9dad0a
-- title:
--   Published: discrete Series Classification iff
-- statement:
--   The Published construction uses the discrete Series Classification iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesClassificationIff.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesClassificationIff.lean#L38-L38

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.discreteSeriesClassification_iff : DiscreteSeriesClassification ↔ DSClass := by sorry
