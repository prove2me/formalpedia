-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mk_logTermJ_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:30:17.35049+00:00
-- url     : https://prove2.me/submissions/abd48b4d-c493-4559-9e89-c764fe6904d9

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_84.hex_68.Thm_GroundTheory_PAdicHodge_ACris_mk_dpow_eq_zero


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x δ : AInf K p} (hx : x ∈ pdIdeal K p) (hδ : δ ∈ RingHom.ker θ)
    (hz : x + δ ∈ pdIdeal K p) (n : ℕ) :
    Ideal.Quotient.mk (kerAway K p ^ 2) (logTermJ hz n : 𝔸) -
        Ideal.Quotient.mk (kerAway K p ^ 2) (logTermJ hx n : 𝔸) =
      Ideal.Quotient.mk (kerAway K p ^ 2) (algebraMap (AInf K p) 𝔸 ((-x) ^ n * δ)) := by
  have hS : Ideal.Quotient.mk (kerAway K p ^ 2)
      (∑ k ∈ Finset.range n, dpow k x * dpow (n + 1 - k) δ) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k hk => by
      rw [map_mul, mk_dpow_eq_zero hδ (by have := Finset.mem_range.1 hk; omega), mul_zero]
  rw [← map_sub, coe_logTermJ, coe_logTermJ, dpow_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.add_sub_cancel_left, Nat.sub_self, dpow_zero, dpow_one]
  have e : (-1) ^ n * (n.factorial : 𝔸) * (∑ k ∈ Finset.range n, dpow k x * dpow (n + 1 - k) δ +
      dpow n x * algebraMap (AInf K p) 𝔸 δ + dpow (n + 1) x * 1) -
      (-1) ^ n * (n.factorial : 𝔸) * dpow (n + 1) x =
      (-1) ^ n * (n.factorial : 𝔸) * ∑ k ∈ Finset.range n, dpow k x * dpow (n + 1 - k) δ +
        algebraMap (AInf K p) 𝔸 ((-x) ^ n * δ) := by
    rw [map_mul, map_pow, map_neg, neg_pow (algebraMap (AInf K p) 𝔸 x), ← factorial_mul_dpow]
    ring
  rw [e, map_add, map_mul, hS, mul_zero, zero_add]
end GroundTheory.PAdicHodge.ACris
