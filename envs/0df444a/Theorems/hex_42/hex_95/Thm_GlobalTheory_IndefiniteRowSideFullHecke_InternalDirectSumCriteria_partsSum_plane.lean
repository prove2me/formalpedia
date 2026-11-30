-- Prove2me | Theorems.hex_42.hex_95.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InternalDirectSumCriteria_partsSum_plane
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_plane
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:42.88487+00:00
-- url     : https://prove2.me/theorems/42950df6-066a-5738-afa2-131a4e805232
-- title:
--   Internal Direct Sum Criteria: parts Sum plane
-- statement:
--   The Internal Direct Sum Criteria construction uses the parts Sum plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L26-L35

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v

theorem GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_plane (R : Ranks) :
    PartsSum R (fun _ => ℂ × ℂ)
      (fun _ (b : Bool) => cond b (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) (LinearMap.range (LinearMap.inr ℂ ℂ ℂ))) := by sorry
