-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_logJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:03:31.840761+00:00
-- url     : https://prove2.me/submissions/507fbe9d-40ad-449d-9394-9d319348395a

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_e4.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_logJ_eq_of_isAdicSum
import Theorems.hex_00.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_phi_logTermJA
import Theorems.hex_88.hex_11.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_phi
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (hφ : φ x ∈ pdIdeal K p) :
    phi K p (logJ hx) = logJ hφ :=
  (logJ_eq_of_isAdicSum (((isAdicSum_logJ hx).map (phi K p) span_p_le_comap_phi).congr
    (phi_logTermJA hx hφ))).symm
end GroundTheory.PAdicHodge.ACris
