-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_sub_p_mul_eq_of_iterate_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:01:28.498978+00:00
-- url     : https://prove2.me/submissions/2455b726-5ba1-481d-aafc-bd513c14a2d6

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {R : Type*} [CommRing R] [Algebra ℚ_[p] R] (f : R →+* R)
    (hf : ∀ q : ℚ_[p], f (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q) {ν : R} {d : ℕ} (hd : 0 < d)
    (hν : f^[d] ν = ν) :
    ∃ a : R, f a - (p : R) * a = ν ∧
      ∀ g : R →+* R, (∀ q : ℚ_[p], g (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q) →
        (∀ x, g (f x) = f (g x)) → g ν = ν → g a = a := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set A := algebraMap ℚ_[p] R with hA
  set q : ℚ_[p] := (p : ℚ_[p]) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast hp.out.ne_zero
  have hne : q⁻¹ ^ e - q ≠ 0 := by
    intro h
    have h1 : q ^ (e + 1) = 1 := by
      have h' : q⁻¹ ^ e = q := sub_eq_zero.1 h
      calc q ^ (e + 1) = q ^ e * q := pow_succ q e
        _ = q ^ e * q⁻¹ ^ e := by rw [h']
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have h2 : ((p ^ (e + 1) : ℕ) : ℚ_[p]) = ((1 : ℕ) : ℚ_[p]) := by
      rw [Nat.cast_pow, Nat.cast_one]; exact h1
    have h3 := Nat.cast_injective h2
    have h4 : 1 < p ^ (e + 1) := Nat.one_lt_pow (Nat.succ_ne_zero e) hp.out.one_lt
    omega
  set c := (q⁻¹ ^ e - q)⁻¹ with hc
  have hpA : (p : R) = A q := by rw [hq, map_natCast]
  refine ⟨∑ k ∈ Finset.range (e + 1), A (c * q⁻¹ ^ k) * f^[k] ν, ?_, ?_⟩
  · have h1 : f (∑ k ∈ Finset.range (e + 1), A (c * q⁻¹ ^ k) * f^[k] ν) =
        ∑ k ∈ Finset.range e, A (c * q⁻¹ ^ k) * f^[k + 1] ν + A (c * q⁻¹ ^ e) * ν := by
      rw [map_sum, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by
          rw [map_mul, hf, ← Function.iterate_succ_apply' f]
      · rw [map_mul, hf, ← Function.iterate_succ_apply' f, hν]
    have h2 : (p : R) * ∑ k ∈ Finset.range (e + 1), A (c * q⁻¹ ^ k) * f^[k] ν =
        ∑ k ∈ Finset.range e, A (c * q⁻¹ ^ k) * f^[k + 1] ν + A (q * c) * ν := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by
          rw [hpA, ← mul_assoc, ← map_mul]
          congr 2
          linear_combination (c * q⁻¹ ^ k) * mul_inv_cancel₀ hq0
      · rw [hpA, ← mul_assoc, ← map_mul, pow_zero, mul_one, Function.iterate_zero, id]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub, mul_comm q c, ← mul_sub,
      hc, inv_mul_cancel₀ hne, map_one, one_mul]
  · intro g hg hgf hgν
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hg]
    congr 1
    have : ∀ m, g (f^[m] ν) = f^[m] ν := by
      intro m
      induction m with
      | zero => exact hgν
      | succ m ih => rw [Function.iterate_succ_apply', hgf, ih]
    exact this k
end GroundTheory.PAdicHodge
