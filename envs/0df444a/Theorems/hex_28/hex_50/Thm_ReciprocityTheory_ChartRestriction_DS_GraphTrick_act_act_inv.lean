-- Prove2me | Theorems.hex_28.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_act_act_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_act_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:58.314626+00:00
-- url     : https://prove2.me/theorems/28501ee0-5853-55ac-9775-417d1ed0153f
-- title:
--   Graph Trick: act act inv
-- statement:
--   The Graph Trick construction uses the act act inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L76-L84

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
variable {ρ}

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_act_inv (hone : ρ 1 = 1) (hmul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (h : G)
    (p : WithLp 2 (H × Lp ℂ 2 μ)) : act ρ hR h (act ρ hR h⁻¹ p) = p := by sorry
