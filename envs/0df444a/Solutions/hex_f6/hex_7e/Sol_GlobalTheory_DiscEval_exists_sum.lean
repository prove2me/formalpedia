-- Prove2me | solution 1 for GlobalTheory.DiscEval.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:29.592474+00:00
-- url     : https://prove2.me/submissions/cb4b713a-3375-425b-b2f5-4a0e1e1eeb2a

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
theorem _root_.solution [h : IsPrecomplete (Ideal.span {(p : C)}) C] {N : ℕ} (hN : 0 < N) (t : ℕ → C)
    (ht : ∀ k, (p : C) ^ (k / N) ∣ t k) : ∃ S : C, ∀ n, (p : C) ^ (n / N) ∣ ∑ k ∈ range n, t k - S := by
  have h1 : ∀ m n, m ≤ n → (p : C) ^ (m / N) ∣ ∑ k ∈ range m, t k - ∑ k ∈ range n, t k := fun m n hmn => by
    rw [← neg_sub, dvd_neg, ← sum_Ico_eq_sub _ hmn]
    exact dvd_sum fun k hk => (pow_dvd_pow _ (Nat.div_le_div_right (mem_Ico.1 hk).1)).trans (ht k)
  obtain ⟨S, hS⟩ := h.prec' (fun n => ∑ k ∈ range (n * N), t k) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have := h1 _ _ (Nat.mul_le_mul_right N hmn)
    rwa [Nat.mul_div_cancel _ hN] at this
  refine ⟨S, fun n => ?_⟩
  have h2 := hS (n / N)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have h3 := h1 _ _ (Nat.div_mul_le_self n N)
  rw [Nat.mul_div_cancel _ hN] at h3
  have := dvd_sub h2 h3
  rwa [show ∀ u v w : C, u - v - (u - w) = w - v from fun u v w => by ring] at this
end GlobalTheory.DiscEval
