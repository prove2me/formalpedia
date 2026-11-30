-- Prove2me | Theorems.hex_3e.hex_20.Thm_GroundTheory_PAdicHodge_WittLift_exists_eq_p_smul_of_red
-- name    : GroundTheory.PAdicHodge.WittLift.exists_eq_p_smul_of_red
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:16:28.629801+00:00
-- url     : https://prove2.me/theorems/3e204a7a-18dc-40ec-9eeb-cf647fd40741
-- title:
--   Witt Lift: exists eq p smul of red
-- statement:
--   The Witt Lift construction uses the exists eq p smul of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L180-L187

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
variable [PerfectRing k p]
omit [Fintype ι]

theorem GroundTheory.PAdicHodge.WittLift.exists_eq_p_smul_of_red (x : ι → 𝕎 k) (h : red x = 0) : ∃ y, x = (p : 𝕎 k) • y := by sorry
