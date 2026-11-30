-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_periodT_eq_mu_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:30:50.6498+00:00
-- url     : https://prove2.me/submissions/9cd6bd33-09e2-4a2a-8007-e5677c22a8b3

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Theorems.hex_e4.hex_52.Thm_GroundTheory_PAdicHodge_ACris_factorization_succ_le_div
import Theorems.hex_b5.hex_70.Thm_GroundTheory_PAdicHodge_ACris_add_factorization_succ_le_div
import Theorems.hex_28.hex_51.Thm_GroundTheory_PAdicHodge_ACris_exists_mu_pow_eq_pow_mem
import Theorems.hex_44.hex_bc.Thm_GroundTheory_PAdicHodge_ACris_mem_jacobson_of_pow_mem
import Theorems.hex_31.hex_41.Thm_GroundTheory_PAdicHodge_ACris_coe_dpowZero
import Theorems.hex_07.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_log_eq_of_isAdicSum
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_28.hex_c9.Thm_GroundTheory_PAdicHodge_isAdicSum_of_eq_zero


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
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) :
    ∃ u : ACris K p, IsUnit u ∧
      periodT hε = algebraMap (AInf K p) (ACris K p) (AInf.mu ε) * u := by
  obtain ⟨c, hc, hcp⟩ := exists_mu_pow_eq_pow_mem hε hζ
  set M : ACrisZero K p := algebraMap (AInf K p) (ACrisZero K p) (AInf.mu ε) with hM
  have hw : ∀ n : ℕ, ∃ w : AInf K p,
      ((n + 1 : ℕ) : AInf K p) * w = (p : AInf K p) ^ (n + 1).factorization p :=
    fun n => exists_natCast_mul_eq_pow (Nat.succ_ne_zero n) le_rfl
  choose w hw using hw
  let V : ℕ → ACrisZero K p := fun n => (-1) ^ n * M ^ (n % (p - 1)) * c ^ (n / (p - 1)) *
    algebraMap (AInf K p) (ACrisZero K p) (w n)
  let U : ℕ → ACrisZero K p := fun n =>
    (p : ACrisZero K p) ^ (n / (p - 1) - (n + 1).factorization p) * V n

  have hU : ∀ n : ℕ, ((n + 1 : ℕ) : ACrisZero K p) * U n = (-1) ^ n * M ^ n := by
    intro n
    have hk := factorization_succ_le_div (p := p) n
    have hwn : ((n + 1 : ℕ) : ACrisZero K p) * algebraMap (AInf K p) (ACrisZero K p) (w n) =
        (p : ACrisZero K p) ^ (n + 1).factorization p := by
      rw [← map_natCast (algebraMap (AInf K p) (ACrisZero K p)), ← map_mul, hw n, map_pow,
        map_natCast]
    have hMn : M ^ n = M ^ (n % (p - 1)) * ((p : ACrisZero K p) * c) ^ (n / (p - 1)) := by
      rw [← hc, ← pow_mul, ← pow_add, Nat.mod_add_div]
    calc ((n + 1 : ℕ) : ACrisZero K p) * U n
        = (-1) ^ n * M ^ (n % (p - 1)) * c ^ (n / (p - 1)) *
            ((p : ACrisZero K p) ^ (n / (p - 1) - (n + 1).factorization p) *
              (((n + 1 : ℕ) : ACrisZero K p) * algebraMap (AInf K p) (ACrisZero K p) (w n))) := by
          simp only [U, V]; ring
      _ = (-1) ^ n * M ^ (n % (p - 1)) * c ^ (n / (p - 1)) * (p : ACrisZero K p) ^ (n / (p - 1)) := by
          rw [hwn, pow_sub_mul_pow _ hk]
      _ = (-1) ^ n * M ^ n := by rw [hMn, mul_pow]; ring

  have hlog : ∀ n : ℕ, logTermZero (mu_mem_ker hε) n = M * U n := by
    intro n
    have h1 := isUnit_natCast (K := K) (p := p) (Nat.succ_ne_zero n)
    apply Subtype.ext
    apply h1.mul_left_cancel
    have e1 : ((n + 1 : ℕ) : ACrisZero K p) * logTermZero (mu_mem_ker hε) n =
        ((n + 1 : ℕ) : ACrisZero K p) * (M * U n) := by
      have hfac : ((n + 1 : ℕ) : ACrisZero K p) * (n.factorial : ACrisZero K p) *
          dpowZero (mu_mem_ker hε) (n + 1) = M ^ (n + 1) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, SubringClass.coe_natCast, coe_dpowZero, Subalgebra.coe_pow,
          hM, Subalgebra.coe_algebraMap]
        rw [← Nat.cast_mul, ← Nat.factorial_succ, factorial_mul_dpow]
      calc ((n + 1 : ℕ) : ACrisZero K p) * logTermZero (mu_mem_ker hε) n
          = (-1) ^ n * (((n + 1 : ℕ) : ACrisZero K p) * (n.factorial : ACrisZero K p) *
              dpowZero (mu_mem_ker hε) (n + 1)) := by rw [logTermZero]; ring
        _ = ((n + 1 : ℕ) : ACrisZero K p) * (M * U n) := by
          rw [hfac, mul_left_comm, hU n]; ring
    have e2 := congrArg (fun y : ACrisZero K p => (y : 𝔸)) e1
    simpa only [Subalgebra.coe_mul, SubringClass.coe_natCast] using e2

  have hsmall : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      algebraMap (ACrisZero K p) (ACris K p) (U n) ∈ 𝔭 ^ j := by
    intro j
    refine ⟨2 * (p - 1) * j + 3 * p, fun n hn => ?_⟩
    have hj := add_factorization_succ_le_div (p := p) hn
    have hle : j ≤ n / (p - 1) - (n + 1).factorization p := by omega
    simp only [U, map_mul, map_pow, map_natCast]
    refine Ideal.pow_le_pow_right hle (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  obtain ⟨u, hu⟩ := exists_isAdicSum (I := 𝔭)
    (a := fun n => algebraMap (ACrisZero K p) (ACris K p) (U n)) hsmall
  have hMc : algebraMap (ACrisZero K p) (ACris K p) M =
      algebraMap (AInf K p) (ACris K p) (AInf.mu ε) := (AdicCompletion.algebraMap_apply _ _).symm
  have ht : periodT hε = algebraMap (AInf K p) (ACris K p) (AInf.mu ε) * u := by
    refine log_eq_of_isAdicSum ((hu.mul_left (algebraMap (ACrisZero K p) (ACris K p) M)).congr
      fun n => ?_) |>.trans ?_
    · rw [logTerm, hlog]; exact (map_mul _ _ _).symm
    · rw [hMc]
  refine ⟨u, Ideal.isUnit_of_sub_one_mem_jacobson_bot u ?_, ht⟩

  set J := (⊥ : Ideal (ACris K p)).jacobson
  have hMJ : algebraMap (ACrisZero K p) (ACris K p) M ∈ J := by
    refine mem_jacobson_of_pow_mem (m := p - 1) ?_
    rw [← map_pow, hc, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hcJ : algebraMap (ACrisZero K p) (ACris K p) c ∈ J := by
    refine mem_jacobson_of_pow_mem (m := p) ?_
    rw [← map_pow]
    have := Ideal.mem_map_of_mem (algebraMap (ACrisZero K p) (ACris K p)) hcp
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  have hU0 : U 0 = 1 := by
    have h0 := hw 0
    simp only [zero_add, Nat.cast_one, one_mul, Nat.factorization_one, Finsupp.coe_zero,
      Pi.zero_apply, pow_zero] at h0
    simp [U, V, h0]
  have hUJ : ∀ n : ℕ, 1 ≤ n → algebraMap (ACrisZero K p) (ACris K p) (U n) ∈ J := by
    intro n hn
    simp only [U, V, map_mul, map_pow, map_neg, map_one]
    rcases Nat.eq_zero_or_pos (n % (p - 1)) with hr | hr
    · have hq : 0 < n / (p - 1) := by
        have := Nat.mod_add_div n (p - 1)
        rcases Nat.eq_zero_or_pos (n / (p - 1)) with h | h
        · rw [h, hr, mul_zero, add_zero] at this; omega
        · exact h
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_))
      exact Ideal.pow_mem_of_mem _ hcJ _ hq
    · refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ ?_)))
      exact Ideal.pow_mem_of_mem _ hMJ _ hr
  have hsum : IsAdicSum 𝔭 (fun n => algebraMap (ACrisZero K p) (ACris K p) (U n) -
      if n = 0 then 1 else 0) (u - 1) := by
    have h1 : IsAdicSum 𝔭 (fun n : ℕ => if n = 0 then (1 : ACris K p) else 0) 1 := by
      have := isAdicSum_of_eq_zero (I := 𝔭) (a := fun n : ℕ => if n = 0 then (1 : ACris K p) else 0)
        (m := 1) fun n hn => by simp only [ite_eq_right_iff]; omega
      simpa using this
    exact hu.sub h1
  refine hsum.mem (k := 1) (by rw [pow_one]; exact IsAdicComplete.le_jacobson_bot _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hU0]
  · rw [if_neg hn.ne', sub_zero]
    exact hUJ n hn
end GroundTheory.PAdicHodge.ACris
