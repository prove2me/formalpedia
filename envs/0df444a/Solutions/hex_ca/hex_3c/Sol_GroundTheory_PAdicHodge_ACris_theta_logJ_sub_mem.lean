-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.theta_logJ_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:06:04.755978+00:00
-- url     : https://prove2.me/submissions/0d0e7200-30c9-451f-a1dd-949311ea202d

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_8c.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_thetaZero_logTermJ_zero
import Theorems.hex_41.hex_b8.Thm_GroundTheory_PAdicHodge_ACris_thetaZero_logTermJ_mem
import Theorems.hex_87.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_theta_of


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
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) {c : 𝒪}
    (hc : θ x = (p : 𝒪) ^ 2 * c) : theta K p (logJ hx) - θ x ∈ Ideal.span {(p : 𝒪) ^ 3} := by
  have hle : 𝔭 ≤ (Ideal.span {(p : 𝒪)}).comap (theta K p) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨N, hN⟩ := (isAdicSum_logJ hx).map (theta K p) hle 3
  have h := hN (N + 1) (Nat.le_succ N)
  have ht : ∀ n, theta K p (logTermJA hx n) = thetaZero K p (logTermJ hx n) := fun n => by
    rw [logTermJA, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      theta_of]
  simp only [ht] at h
  rw [Finset.sum_range_succ', thetaZero_logTermJ_zero, Ideal.span_singleton_pow] at h
  have hs : ∑ n ∈ Finset.range N, thetaZero K p (logTermJ hx (n + 1)) ∈
      Ideal.span {(p : 𝒪) ^ 3} :=
    Ideal.sum_mem _ fun n _ => thetaZero_logTermJ_mem hx hc n
  have := add_mem h hs
  convert this using 1
  ring
end GroundTheory.PAdicHodge.ACris
