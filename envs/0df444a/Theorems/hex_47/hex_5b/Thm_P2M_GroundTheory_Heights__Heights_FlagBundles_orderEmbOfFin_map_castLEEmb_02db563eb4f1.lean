-- Prove2me | Theorems.hex_47.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:04.626333+00:00
-- url     : https://prove2.me/theorems/475b7106-62ad-4bb1-8eed-297ac4669c0f
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles order Emb Of Fin map cast LEEmb 02db563eb4f1: P2 M Ground Theory Heights  Heights Flag Bundles order Emb Of Fin map cast LEEmb 02db563eb4f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles order Emb Of Fin map cast LEEmb 02db563eb4f1 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles order Emb Of Fin map cast LEEmb 02db563eb4f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGramSumOfMinors.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGramSumOfMinors.lean#L12-L21

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGramSumOfMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
open scoped ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1 {l N : ℕ} (hl : l ≤ N)
    (h : ((univ : Finset (Fin l)).map (Fin.castLEEmb hl)).card = l) :
    (((univ : Finset (Fin l)).map (Fin.castLEEmb hl)).orderEmbOfFin h : Fin l → Fin N) =
      Fin.castLE hl := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«orderEmbOfFin_map_castLEEmb» := P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1
