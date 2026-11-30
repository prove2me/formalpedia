-- Prove2me | Theorems.hex_1d.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_a_gt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.a_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:20:17.520571+00:00
-- url     : https://prove2.me/theorems/1de5b7cd-e360-5278-887a-0a9d91de8333
-- title:
--   TDAux: a gt
-- statement:
--   The TDAux construction uses the a gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/MemLpOfBound.lean#L88-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/MemLpOfBound.lean#L88-L103

import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.a_gt {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {h : ℝ} (hneed : hNeed ε < h) (hq0 : 1 ≤ S7.q0 ε) :
    8 * ((2 * r + k + 1 : ℕ) : ℝ) * (S7.q0 ε : ℝ) + 1 < aExp ε h := by sorry
