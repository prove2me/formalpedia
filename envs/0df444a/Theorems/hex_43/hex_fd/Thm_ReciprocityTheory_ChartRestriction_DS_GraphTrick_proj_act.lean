-- Prove2me | Theorems.hex_43.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_proj_act
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.proj_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:36:00.260672+00:00
-- url     : https://prove2.me/theorems/43fd36a0-74b7-409b-83e7-e4220562d59c
-- title:
--   Graph Trick: proj act
-- statement:
--   The Graph Trick construction uses the proj act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L102-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L102-L120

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
variable {ρ : G → (H →L[ℂ] H)} (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.proj_act (hone : ρ 1 = 1) (hmul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (w₀ : H) [(graph μ ρ w₀).HasOrthogonalProjection] (h : G) (y : WithLp 2 (H × Lp ℂ 2 μ)) :
    (graph μ ρ w₀).starProjection (act ρ hR h y) = act ρ hR h ((graph μ ρ w₀).starProjection y) := by sorry
