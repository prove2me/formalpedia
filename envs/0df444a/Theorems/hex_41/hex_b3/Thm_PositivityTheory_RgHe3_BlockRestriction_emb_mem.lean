-- Prove2me | Theorems.hex_41.hex_b3.Thm_PositivityTheory_RgHe3_BlockRestriction_emb_mem
-- name    : PositivityTheory.RgHe3.BlockRestriction.emb_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:03:47.098483+00:00
-- url     : https://prove2.me/theorems/41b304fe-ff3a-57a9-b46f-db404c287cb5
-- title:
--   Block Restriction: emb mem
-- statement:
--   The Block Restriction construction uses the emb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/EmbeddingContinuity/BlockEmbedConjTranspose.lean#L103-L113

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mem
import Theorems.hex_b3.hex_e9.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_emb_mem
import Theorems.hex_38.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_emb_mem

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

theorem PositivityTheory.RgHe3.BlockRestriction.emb_mem {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)} (hF : Fits ε ε' e)
    {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ UJset ε') : emb e h ∈ UJset ε := by sorry
