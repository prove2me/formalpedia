-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phiZero_logTermJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:46:33.85543+00:00
-- url     : https://prove2.me/submissions/ee729420-009f-4e06-ad60-98e2aded176d

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_ee.hex_73.Thm_GroundTheory_PAdicHodge_ACris_coe_phiZero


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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (hφ : φ x ∈ pdIdeal K p) (n : ℕ) :
    phiZero K p (logTermJ hx n) = logTermJ hφ n := by
  apply Subtype.ext
  rw [coe_phiZero, coe_logTermJ, coe_logTermJ, map_mul, map_mul, map_pow, map_neg, map_one,
    map_natCast, phiAway_dpow]
end GroundTheory.PAdicHodge.ACris
