-- Prove2me | Theorems.hex_00.hex_23.Thm_P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204
-- name    : P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:48.649827+00:00
-- url     : https://prove2.me/theorems/0023f888-366e-5153-b3d5-52ad741f1d47
-- title:
--   P2 M Positivity Theory Rg He3 Block Restriction continuous emb  6b99d0bd6204: P2 M Positivity Theory Rg He3 Block Restriction continuous emb  6b99d0bd6204
-- statement:
--   The P2 M Positivity Theory Rg He3 Block Restriction continuous emb  6b99d0bd6204 construction uses the P2 M Positivity Theory Rg He3 Block Restriction continuous emb  6b99d0bd6204 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L115-L118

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

theorem P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204 (e : Fin n ⊕ Unit ≃ Fin (n + 1)) : Continuous fun h : Matrix (Fin n) (Fin n) ℂ => emb e h := by sorry

alias «PositivityTheory».«RgHe3».«BlockRestriction».«continuous_emb'» := P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204
