-- Prove2me | Theorems.hex_12.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_rt_rt_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.rt_rt_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:41.954652+00:00
-- url     : https://prove2.me/theorems/12dc72fd-756c-5085-a109-7c55a4e815a1
-- title:
--   Graph Trick: rt rt inv
-- statement:
--   The Graph Trick construction uses the rt rt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L56-L61

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.rt_rt_inv (h : G) (f : Lp ℂ 2 μ) : rt hR h (rt hR h⁻¹ f) = f := by sorry
