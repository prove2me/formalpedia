-- Prove2me | Theorems.hex_42.hex_84.Thm_GroundTheory_PAdicHodge_tiltGal_epsPow
-- name    : GroundTheory.PAdicHodge.tiltGal_epsPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:57.680027+00:00
-- url     : https://prove2.me/theorems/42841b1a-9187-547d-a306-24aa38d967d2
-- title:
--   PAdic Hodge: tilt Gal eps Pow
-- statement:
--   The PAdic Hodge construction uses the tilt Gal eps Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L159-L166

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

theorem GroundTheory.PAdicHodge.tiltGal_epsPow {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (σ : Gal(PadicAlgCl p/K)) (a : ℤ_[p]) :
    tiltGal σ (epsPow hε a) = epsPow hε ((cycloChar K σ : ℤ_[p]) * a) := by sorry
