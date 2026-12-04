-- Prove2me | Theorems.hex_06.hex_e7.Thm_GroundTheory_PAdicHodge_ACris_norm_sub_pow_sub_le
-- name    : GroundTheory.PAdicHodge.ACris.norm_sub_pow_sub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:46:52.750212+00:00
-- url     : https://prove2.me/theorems/06e77b9d-50a8-5fc4-9571-46dc2dda92c8
-- title:
--   ACris: norm sub pow sub le
-- statement:
--   The ACris construction uses the norm sub pow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L100-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L100-L125

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.norm_sub_pow_sub_le {F : Type*} [NormedField F] [IsUltrametricDist F] (hpF : ‖(p : F)‖ < 1)
    {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖(a - b) ^ p ^ k - (a ^ p ^ k - b ^ p ^ k)‖ ≤ ‖(p : F)‖ := by sorry
