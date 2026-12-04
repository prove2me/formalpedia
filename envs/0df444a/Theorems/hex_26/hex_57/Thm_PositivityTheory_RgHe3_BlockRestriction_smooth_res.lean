-- Prove2me | Theorems.hex_26.hex_57.Thm_PositivityTheory_RgHe3_BlockRestriction_smooth_res
-- name    : PositivityTheory.RgHe3.BlockRestriction.smooth_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:04.061828+00:00
-- url     : https://prove2.me/theorems/265733f0-21c1-5abd-a50c-d1ca56b3f73d
-- title:
--   Block Restriction: smooth res
-- statement:
--   The Block Restriction construction uses the smooth res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L141-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L141-L149

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.BlockRestriction
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem PositivityTheory.RgHe3.BlockRestriction.smooth_res {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)} (hF : Fits ε ε' e)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {v : H} (hv : IsSmoothVecU ε π v) :
    IsSmoothVecU ε' (res e π) v := by sorry
