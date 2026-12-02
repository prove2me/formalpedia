-- Prove2me | Theorems.hex_21.hex_6f.Thm_GlobalTheory_T_measure_compl_nonvanishingSet_eq_zero_of_dense
-- name    : GlobalTheory.T.measure_compl_nonvanishingSet_eq_zero_of_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:02:09.826303+00:00
-- url     : https://prove2.me/theorems/216f8b4b-0a73-5a95-9f40-fbfd043d8ac5
-- title:
--   T: measure compl nonvanishing Set eq zero of dense
-- statement:
--   The T construction uses the measure compl nonvanishing Set eq zero of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureComplNonvanishingSetEqZeroOfDenseStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureComplNonvanishingSetEqZeroOfDenseStatement.lean#L10-L11

import Mathlib
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDense
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measure_compl_nonvanishingSet_eq_zero_of_dense : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (Λ : La) (τ : ι → Y → ℂ), A.IsSec Λ τ → Dense (nz A τ) → A.mu (nz A τ)ᶜ = 0 := by sorry
