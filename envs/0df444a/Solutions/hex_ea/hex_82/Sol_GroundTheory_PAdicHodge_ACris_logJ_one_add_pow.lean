-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.logJ_one_add_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:26.884665+00:00
-- url     : https://prove2.me/submissions/f1c90fed-9e88-48db-bf64-a9516fecfc3b

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_e4.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_logJ_eq_of_isAdicSum
import Theorems.hex_93.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_sum_p_mul_logTermJ_sub_mem
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left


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
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) :
    logJ (one_add_pow_sub_one_mem_pdIdeal hx) = (p : ACris K p) * logJ hx := by
  have hs := (isAdicSum_logJ hx).mul_left (p : ACris K p)
  apply logJ_eq_of_isAdicSum
  intro k
  obtain ⟨N, hN⟩ := hs k
  refine ⟨max N (p * (p * k + 1)), fun M hM => ?_⟩
  have h1 := hN M (le_of_max_le_left hM)
  have h2 : ∑ n ∈ Finset.range M, (p : ACris K p) * logTermJA hx n -
      ∑ n ∈ Finset.range M, logTermJA (one_add_pow_sub_one_mem_pdIdeal hx) n ∈ 𝔭 ^ k := by
    have h := algebraMap_mem_pow (sum_p_mul_logTermJ_sub_mem hx (le_of_max_le_right hM))
    rw [map_sub, map_sum, map_sum] at h
    simpa only [map_mul, map_natCast, logTermJA] using h
  have := add_mem h1 h2
  simp only at this
  rwa [sub_add_sub_cancel] at this
end GroundTheory.PAdicHodge.ACris
