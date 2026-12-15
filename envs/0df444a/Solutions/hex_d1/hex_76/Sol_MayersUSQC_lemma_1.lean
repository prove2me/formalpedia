-- Prove2me | solution 1 for MayersUSQC.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:31:00.451553+00:00
-- url     : https://prove2.me/submissions/efe9915e-80d0-4c0b-84dc-e1fb6ccdfad3

import Mathlib
import Definitions.hex_cb.hex_a5.Def_MayersUSQC_Privacy

open MayersUSQC

theorem solution {V : Type*} {m : V → ℕ} (p : KeyView V m → ℝ) (hp : IsKeyViewLaw p)
    (P : V → Prop) (hnull : ∀ v, ¬ P v → m v = 0) (σ ξ : ℝ) (mmax : ℕ)
    (hσ : 0 < σ) (_hξ : 0 < ξ) (hmmax : 0 < mmax)
    (h1 : ∀ v, m v ≤ mmax)
    (h2 : probEvent p (fun x => P x.1 ∧ ¬ IsInformative p σ x) ≤ ξ) :
    privacySum p ≤ (mmax : ℝ) * ξ + σ / Real.log 2 := by
  classical
  let S := hp.2.1.toFinset
  have out (x : KeyView V m) (hx : x ∉ S) : p x = 0 := by
    simpa [S, Function.mem_support] using hx
  have hlen (l : ℕ) : probLen p l = ∑ x ∈ S, if m x.1 = l then p x else 0 := by
    exact tsum_eq_sum fun x hx => by simp [out x hx]
  have hmass : ∑ x ∈ S, p x = 1 := (tsum_eq_sum out).symm.trans hp.2.2
  let L := Finset.range (mmax + 1)
  have hin (v : V) : m v ∈ L := Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 v))
  have hterm (l : ℕ) :
      probLen p l * ((l : ℝ) - condEntropyLen p l) =
        ∑ x ∈ S, if m x.1 = l then
          p x * ((m x.1 : ℝ) + Real.logb 2 (condKey p x)) else 0 := by
    unfold condEntropyLen
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [out x hx]), sub_neg_eq_add,
      mul_add, Finset.mul_sum]
    conv_lhs => lhs; rw [hlen, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases he : m x.1 = l
    · have hp0 : 0 < p x := lt_of_le_of_ne (hp.1 x)
        (Ne.symm (by simpa [S, Function.mem_support] using hx))
      have hl : 0 < probLen p l := by
        rw [hlen]
        exact Finset.sum_pos' (fun y _ => by split <;> simp [hp.1])
          ⟨x, hx, by simpa [he] using hp0⟩
      simp only [he, if_true]
      field_simp
    · simp [he]
  have hsum : privacySum p =
      ∑ x ∈ S, p x * ((m x.1 : ℝ) + Real.logb 2 (condKey p x)) := by
    unfold privacySum
    simp_rw [hterm]
    rw [tsum_eq_sum (s := L), Finset.sum_comm]
    · simp [hin]
    · intro l hl
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun e : m x.1 = l => hl (e ▸ hin x.1))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoint (x : KeyView V m) (hx : x ∈ S) :
      p x * ((m x.1 : ℝ) + Real.logb 2 (condKey p x)) ≤
        (mmax : ℝ) * (if P x.1 ∧ ¬ IsInformative p σ x then p x else 0) +
          (σ / Real.log 2) * p x := by
    have hp0 : 0 < p x := lt_of_le_of_ne (hp.1 x)
      (Ne.symm (by simpa [S, Function.mem_support] using hx))
    have hv : p x ≤ probView p x.1 :=
      Finset.single_le_sum (f := fun k => p ⟨x.1, k⟩) (fun k _ => hp.1 _) (Finset.mem_univ x.2)
    have hc : 0 < condKey p x := div_pos hp0 (hp0.trans_le hv)
    have hc1 : condKey p x ≤ 1 := (div_le_one (hp0.trans_le hv)).mpr hv
    have hn : Real.logb 2 (condKey p x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc.le hc1) hlog.le
    by_cases hi : IsInformative p σ x
    · have hb := (abs_le.mp hi).2
      have hu : (2 : ℝ) ^ m x.1 * condKey p x ≤ 1 + σ := by
        rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m x.1), div_eq_mul_inv]
        linarith
      have ht := (Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) ^ m x.1 * condKey p x by positivity))
      rw [Real.log_mul (by positivity) hc.ne', Real.log_pow] at ht
      rw [if_neg (fun h => h.2 hi), mul_zero, zero_add, mul_comm (σ / _)]
      apply mul_le_mul_of_nonneg_left _ hp0.le
      unfold Real.logb
      rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hlog]
      linarith
    · by_cases hP : P x.1
      · rw [if_pos ⟨hP, hi⟩, mul_comm (mmax : ℝ)]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          ((add_le_of_nonpos_right hn).trans (by exact_mod_cast h1 x.1)) hp0.le) (by positivity)
      · rw [if_neg (fun h => hP h.1), hnull _ hP, Nat.cast_zero, zero_add, mul_zero, zero_add]
        exact (mul_nonpos_of_nonneg_of_nonpos hp0.le hn).trans (by positivity)
  rw [hsum]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass, mul_one]
  unfold probEvent at h2
  rw [tsum_eq_sum (s := S) (fun x hx => by simp [out x hx])] at h2
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h2) (by positivity)) le_rfl
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : P x.1 ∧ ¬ IsInformative p σ x <;> simp [he]
