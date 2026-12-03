-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.theta_logTeich_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:56.517253+00:00
-- url     : https://prove2.me/submissions/af613a9a-cfc2-4006-93b5-22fd06ea997b

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_ca.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_theta_logJ_sub_mem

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
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)})
    {c : 𝒪} (hc : PreTilt.untilt x - 1 = (p : 𝒪) ^ 2 * c) :
    theta K p (logTeich hx) - (p : 𝒪) ^ 2 * c ∈ Ideal.span {(p : 𝒪) ^ 3} := by
  have hθ : θ (AInf.mu (K := K) x) = PreTilt.untilt x - 1 := by
    rw [AInf.mu, map_sub, fontaineTheta_teichmuller, map_one]
  have h := theta_logJ_sub_mem (mu_mem_pdIdeal hx) (c := c) (by rw [hθ, hc])
  rwa [hθ, hc] at h
end GroundTheory.PAdicHodge.ACris
