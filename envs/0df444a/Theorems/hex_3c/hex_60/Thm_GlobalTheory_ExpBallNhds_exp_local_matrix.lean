-- Prove2me | Theorems.hex_3c.hex_60.Thm_GlobalTheory_ExpBallNhds_exp_local_matrix
-- name    : GlobalTheory.ExpBallNhds.exp_local_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:36.044497+00:00
-- url     : https://prove2.me/theorems/3c60726d-c60f-515b-a2da-94917e41fdbf
-- title:
--   Exp Ball Nhds: exp local matrix
-- statement:
--   The Exp Ball Nhds construction uses the exp local matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpBallUMemNhds.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpBallUMemNhds.lean#L22-L28

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpBallNhds

theorem GlobalTheory.ExpBallNhds.exp_local_matrix (n : Type) [Fintype n] [DecidableEq n] :
    (∃ S ∈ 𝓝 (0 : Matrix n n ℂ), Set.InjOn (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) S) ∧
      Filter.map (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) (𝓝 0) = 𝓝 1 := by sorry
