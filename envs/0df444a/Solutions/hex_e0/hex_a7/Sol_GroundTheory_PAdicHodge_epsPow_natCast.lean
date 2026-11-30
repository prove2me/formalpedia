-- Prove2me | solution 1 for GroundTheory.PAdicHodge.epsPow_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:40.904205+00:00
-- url     : https://prove2.me/submissions/729c521b-497f-4095-a5bd-4bc317d29b14

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_62.hex_f6.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_pow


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
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (m : ℕ) : epsPow hε (m : ℤ_[p]) = ε ^ m := by
  refine tilt_ext_untilt fun n => ?_
  rw [untilt_iterate_epsPow, iterate_frobSymm_pow, map_pow, map_natCast]
  refine pow_eq_pow_of_mod_eq (untilt_iterate_pow_eq_one hε n) ?_
  rw [ZMod.val_natCast, Nat.mod_mod]
end GroundTheory.PAdicHodge
