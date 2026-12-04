-- Prove2me | Theorems.hex_33.hex_4e.Thm_GroundTheory_PAdicHodge_ACris_norm_minpoly_coeff_le
-- name    : GroundTheory.PAdicHodge.ACris.norm_minpoly_coeff_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:11:24.58853+00:00
-- url     : https://prove2.me/theorems/334e9087-97f9-59ab-8d45-7ecc90773c40
-- title:
--   ACris: norm minpoly coeff le
-- statement:
--   The ACris construction uses the norm minpoly coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonValue.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonValue.lean#L70-L89

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue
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
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.norm_minpoly_coeff_le (y : PadicAlgCl p) {i : ℕ} (hi : i ≤ (minpoly ℚ_[p] y).natDegree) :
    ‖(minpoly ℚ_[p] y).coeff i‖ ≤ ‖y‖ ^ ((minpoly ℚ_[p] y).natDegree - i) := by sorry
