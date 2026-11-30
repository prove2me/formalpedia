-- Prove2me | Theorems.hex_00.hex_88.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_mat_eq_of_mulVec__74ef5ba79875
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_mat_eq_of_mulVec__74ef5ba79875
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:29.803573+00:00
-- url     : https://prove2.me/theorems/008834da-eb73-5df6-a8e8-1886d14124ca
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S mat eq of mul Vec  74ef5ba79875: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S mat eq of mul Vec  74ef5ba79875
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S mat eq of mul Vec  74ef5ba79875 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S mat eq of mul Vec  74ef5ba79875 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L83-L85

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants
variable (k r : ℕ)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_mat_eq_of_mulVec__74ef5ba79875 {A B : Mat k r} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«IntS».«mat_eq_of_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_mat_eq_of_mulVec__74ef5ba79875
