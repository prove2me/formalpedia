-- Prove2me | Theorems.hex_08.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_wirtingerBar_coord_ed1d72c34d7e
-- name    : P2M_GroundTheory_Heights__Heights_wirtingerBar_coord_ed1d72c34d7e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:31.991935+00:00
-- url     : https://prove2.me/theorems/08dc0ee1-5ad0-5087-a41b-d33ec0b44da8
-- title:
--   P2 M Ground Theory Heights  Heights wirtinger Bar coord ed1d72c34d7e: P2 M Ground Theory Heights  Heights wirtinger Bar coord ed1d72c34d7e
-- statement:
--   The P2 M Ground Theory Heights  Heights wirtinger Bar coord ed1d72c34d7e construction uses the P2 M Ground Theory Heights  Heights wirtinger Bar coord ed1d72c34d7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L31-L36

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_wirtingerBar_coord_ed1d72c34d7e (j k : Fin N) (z : Fin N → ℂ) :
    wirtingerBar (fun w => w k) j z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«wirtingerBar_coord» := P2M_GroundTheory_Heights__Heights_wirtingerBar_coord_ed1d72c34d7e
