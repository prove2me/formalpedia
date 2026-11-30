-- Prove2me | Theorems.hex_12.hex_ed.Thm_PositivityTheory_Rg_Sw_AbsSt_isEmbedding_embK
-- name    : PositivityTheory.Rg.Sw.AbsSt.isEmbedding_embK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:17:27.119698+00:00
-- url     : https://prove2.me/theorems/12edb35a-7660-53d3-b71a-1f6a8b402a9d
-- title:
--   Abs St: is Embedding emb K
-- statement:
--   The Abs St construction uses the is Embedding emb K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IsEmbeddingEmbK.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IsEmbeddingEmbK.lean#L33-L34

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_b1.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IsEmbeddingEmbK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.isEmbedding_embK : Topology.IsEmbedding (embK (n := n)) := by sorry
