-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.theta_phi_iterate_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:47.608715+00:00
-- url     : https://prove2.me/submissions/fc358646-5a6f-4942-90e6-bc6bf8f9a23e

import Mathlib
import Definitions.hex_b0.hex_9e.Def_GroundTheory_PAdicHodge_FontaineLemmaAInf
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_b1.hex_84.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_FontainePhiPowerSubgroups
import Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
import Theorems.hex_6d.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_phi_iterate_algebraMap
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap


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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (n : ℕ) (w : AInf K p) :
    theta K p ((phi K p)^[n] (algebraMap (AInf K p) (ACris K p) w)) = θ ((φ ^ n) w) := by
  rw [phi_iterate_algebraMap, theta_algebraMap]
end GroundTheory.PAdicHodge.ACris
