-- Prove2me | Theorems.hex_2b.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_lg_spec
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.N.lg_spec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:02:07.0947+00:00
-- url     : https://prove2.me/theorems/2be21fcf-ddb0-4cf4-b76a-2c27f972a309
-- title:
--   N: lg spec
-- statement:
--   The N construction uses the lg spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/OneParameterSubgroups/ExpChart.lean#L461-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/OneParameterSubgroups/ExpChart.lean#L461-L480

import Mathlib
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {F : ℕ → Submodule ℝ A} {L : ℕ} {f g : A → A}
variable [FiniteDimensional ℝ A]
variable {st : A →ₗ[ℝ] A}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.N.lg_spec (hF : IsFil F L) (hst : IsAdj F st) {g : A} (hg : g ∈ grpN F st) :
    lg L g ∈ lieN F st ∧ NormedSpace.exp (lg L g) = g := by sorry
