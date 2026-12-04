-- Prove2me | Theorems.hex_18.hex_13.Thm_GroundTheory_PAdicHodge_ACris_gn_padicInt
-- name    : GroundTheory.PAdicHodge.ACris.gn_padicInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:11:25.271825+00:00
-- url     : https://prove2.me/theorems/181371c2-4650-5e67-b9c3-088689237ca9
-- title:
--   ACris: gn padic Int
-- statement:
--   The ACris construction uses the gn padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonValue.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonValue.lean#L53-L65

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

theorem GroundTheory.PAdicHodge.ACris.gn_padicInt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c : ℤ_[p]) :
    gn ℂ_[p] p ρ (algebraMap (AInf ℂ_[p] p) 𝔸 (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p c)) =
      ‖c‖ ^ sig p ρ := by sorry
