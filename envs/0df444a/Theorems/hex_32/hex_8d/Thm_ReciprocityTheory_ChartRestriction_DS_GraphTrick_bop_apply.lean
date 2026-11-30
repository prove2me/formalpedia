-- Prove2me | Theorems.hex_32.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_bop_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.bop_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:35:51.5969+00:00
-- url     : https://prove2.me/theorems/328d7f6c-33ea-49b4-9f00-4c5bfa6c6239
-- title:
--   Graph Trick: bop apply
-- statement:
--   The Graph Trick construction uses the bop apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L127-L128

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

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.bop_apply (Γ : Submodule ℂ (WithLp 2 (H × Lp ℂ 2 μ))) [Γ.HasOrthogonalProjection] (x : H) :
    bop Γ x = (Γ.starProjection (WithLp.toLp 2 (x, (0 : Lp ℂ 2 μ)))).fst := by sorry
