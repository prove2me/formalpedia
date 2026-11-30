-- Prove2me | Theorems.hex_3a.hex_27.Thm_GroundTheory_PAdicHodge_fontaineT_epsPow
-- name    : GroundTheory.PAdicHodge.fontaineT_epsPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:43:41.558328+00:00
-- url     : https://prove2.me/theorems/3a276412-4dd0-5e21-b25f-7065caf7d3f4
-- title:
--   PAdic Hodge: fontaine T eps Pow
-- statement:
--   The PAdic Hodge construction uses the fontaine T eps Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L371-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L371-L373

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.fontaineT_epsPow {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (a : ℤ_[p]) :
    fontaineT (epsPow hε a) (untilt_epsPow hε a) = algebraMap ℚ_[p] 𝔹 (a : ℚ_[p]) * fontaineT ε hε := by sorry
