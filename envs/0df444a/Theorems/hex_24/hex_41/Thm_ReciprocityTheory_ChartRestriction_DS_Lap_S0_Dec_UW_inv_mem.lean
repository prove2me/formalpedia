-- Prove2me | Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_UW_inv_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.UW_inv_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:49:44.679961+00:00
-- url     : https://prove2.me/theorems/24410479-0367-514b-82fc-003dba6c1756
-- title:
--   Dec: UW inv mem
-- statement:
--   The Dec construction uses the UW inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L95-L102

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.UW_inv_mem {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {h : Mat k r} (hh : h ∈ UWset k r z) :
    h⁻¹ ∈ UWset k r z := by sorry
