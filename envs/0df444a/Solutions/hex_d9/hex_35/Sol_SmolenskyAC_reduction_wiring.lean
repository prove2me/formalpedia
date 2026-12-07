-- Prove2me | solution 1 for SmolenskyAC.reduction_wiring
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:35:14.962703+00:00
-- url     : https://prove2.me/submissions/d33c8756-0aaa-43ca-89f9-5d06a51160c9

import Mathlib
import Definitions.hex_8d.hex_94.Def_SmolenskyAC_Wiring

set_option autoImplicit false

namespace SmolenskyAC

lemma countOnes_eq_card {m : ℕ} (z : Fin m → Bool) :
    countOnes z = Fintype.card {j : Fin m // z j = true} := by
  unfold countOnes
  rw [Fintype.card_subtype]

/-- The wiring puts `a` copies of each input and `a (q - s)` constant ones on the wires. -/
lemma count_wiring (a q s n m : ℕ) (ha : 0 < a) (hm : a * n + a * (q - s) ≤ m) (x : Cube n) :
    countOnes (wiring a q s n m x) = a * countOnes x + a * (q - s) := by
  classical
  have hdiv : ∀ i k : ℕ, k < a → (a * i + k) / a = i := by
    intro i k hk
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hk, add_zero]
  have hlt : ∀ i : Fin n, ∀ k : Fin a, a * i.val + k.val < a * n := by
    intro i k
    have h1 : a * i.val + k.val < a * (i.val + 1) := by rw [mul_add, mul_one]; omega
    have h2 : a * (i.val + 1) ≤ a * n := Nat.mul_le_mul_left a i.isLt
    omega
  let f : ({i : Fin n // x i = true} × Fin a) ⊕ Fin (a * (q - s)) → Fin m := fun d =>
    match d with
    | .inl (i, k) => ⟨a * i.1.val + k.val, by have := hlt i.1 k; omega⟩
    | .inr t => ⟨a * n + t.val, by have := t.isLt; omega⟩
  have hf_mem : ∀ d, wiring a q s n m x (f d) = true := by
    intro d
    rcases d with ⟨⟨i, hi⟩, k⟩ | t
    · simp only [f, wiring]
      rw [dif_pos (hlt i k)]
      have : (⟨(a * i.val + k.val) / a, Nat.div_lt_of_lt_mul (hlt i k)⟩ : Fin n) = i :=
        Fin.ext (hdiv i.val k.val k.isLt)
      rw [this, hi]
    · simp only [f, wiring]
      rw [dif_neg (by omega)]
      simp only [decide_eq_true_eq]
      have := t.isLt
      omega
  have hf_inj : Function.Injective f := by
    rintro (⟨⟨i, hi⟩, k⟩ | t) (⟨⟨i', hi'⟩, k'⟩ | t') h <;> simp only [f, Fin.mk.injEq] at h
    · have e1 : i.val = i'.val := by
        have := congrArg (· / a) h
        rwa [hdiv _ _ k.isLt, hdiv _ _ k'.isLt] at this
      have e2 : k.val = k'.val := by
        rw [e1] at h; omega
      have : i = i' := Fin.ext e1
      subst this
      have : k = k' := Fin.ext e2
      subst this
      rfl
    · exfalso; have := hlt i k; omega
    · exfalso; have := hlt i' k'; omega
    · have : t = t' := Fin.ext (by omega)
      rw [this]
  have hf_surj : ∀ j : Fin m, wiring a q s n m x j = true → ∃ d, f d = j := by
    intro j hj
    by_cases h : j.val < a * n
    · have hj' := hj
      simp only [wiring] at hj'
      rw [dif_pos h] at hj'
      refine ⟨.inl (⟨⟨j.val / a, Nat.div_lt_of_lt_mul h⟩, hj'⟩, ⟨j.val % a, Nat.mod_lt _ ha⟩), ?_⟩
      apply Fin.ext
      simp only [f]
      exact Nat.div_add_mod j.val a
    · have hj' := hj
      simp only [wiring] at hj'
      rw [dif_neg h] at hj'
      simp only [decide_eq_true_eq] at hj'
      refine ⟨.inr ⟨j.val - a * n, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [f]
      omega
  rw [countOnes_eq_card, countOnes_eq_card]
  have hcard : Fintype.card {j : Fin m // wiring a q s n m x j = true} =
      Fintype.card (({i : Fin n // x i = true} × Fin a) ⊕ Fin (a * (q - s))) := by
    refine (Fintype.card_congr (Equiv.ofBijective (fun d => (⟨f d, hf_mem d⟩ :
      {j : Fin m // wiring a q s n m x j = true})) ⟨?_, ?_⟩)).symm
    · intro d d' h
      exact hf_inj (congrArg Subtype.val h)
    · rintro ⟨j, hj⟩
      obtain ⟨d, hd⟩ := hf_surj j hj
      exact ⟨d, Subtype.ext hd⟩
  rw [hcard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

end SmolenskyAC

open SmolenskyAC in
theorem solution (q r s n m : ℕ) (hq : 0 < q) (hr : 0 < r) (hqr : q ∣ r) (hs : s < q)
    (hm : r / q * (n + q) ≤ m) (x : Cube n) :
    MODs s q n x = !(MODp r m (wiring (r / q) q s n m x)) := by
  obtain ⟨a, rfl⟩ := hqr
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hr
    · exact h
  have hdiv : q * a / q = a := by rw [mul_comm, Nat.mul_div_cancel _ hq]
  rw [hdiv] at hm ⊢
  have hm' : a * n + a * (q - s) ≤ m := by
    have : a * n + a * (q - s) ≤ a * (n + q) := by rw [mul_add]; have := Nat.mul_le_mul_left a (Nat.sub_le q s); omega
    omega
  unfold MODp MODs
  rw [Bool.not_not, count_wiring a q s n m ha hm']
  set c := countOnes x
  congr 1
  apply propext
  -- `a (c + (q - s)) ≡ 0 [MOD q a]` iff `c ≡ s [MOD q]`
  rw [← mul_add, Nat.modEq_zero_iff_dvd, mul_comm q a, Nat.mul_dvd_mul_iff_left ha,
    ← Nat.modEq_zero_iff_dvd]
  have hq0 : s + (q - s) ≡ 0 [MOD q] := by
    rw [Nat.add_sub_cancel' hs.le, Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact (Nat.ModEq.add_right (q - s) h).trans hq0
  · intro h
    exact Nat.ModEq.add_right_cancel' (q - s) (h.trans hq0.symm)

#print axioms solution
