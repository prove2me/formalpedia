-- Prove2me | Theorems.hex_36.hex_a6.Thm_GroundTheory_PAdicHodge_WittLift_red_sub
-- name    : GroundTheory.PAdicHodge.WittLift.red_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:15:46.619047+00:00
-- url     : https://prove2.me/theorems/36a69098-a910-5ea7-ac6c-13800940a261
-- title:
--   Witt Lift: red sub
-- statement:
--   The Witt Lift construction uses the red sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L168-L170

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}
omit [CharP k p] [Fintype ι]

theorem GroundTheory.PAdicHodge.WittLift.red_sub (x y : ι → 𝕎 k) : red (x - y) = red x - red y := by sorry
