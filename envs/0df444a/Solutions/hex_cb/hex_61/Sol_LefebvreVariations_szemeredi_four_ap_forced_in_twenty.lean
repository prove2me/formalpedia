-- Prove2me | solution 1 for LefebvreVariations.szemeredi_four_ap_forced_in_twenty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:10:23.347249+00:00
-- url     : https://prove2.me/submissions/711c4527-0efa-429d-99ac-b0e09a792b2a

import Mathlib

namespace APSearch

/-- Bits `i - t*d` of `m` are set for every `t = 1..k`. -/
def hasAP (m i d : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => m.testBit (i - (k + 1) * d) && hasAP m i d k

/-- No `d = 1..k` with `(L-1)*d ≤ i` closes an `L`-term AP ending at `i` inside `m`. -/
def okAux (L m i : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => !(decide ((L - 1) * (d + 1) ≤ i) && hasAP m i (d + 1) (L - 1)) && okAux L m i d

/-- Is there an `L`-AP-free set of size `≥ K` extending mask `m` (elements below `i`, `c` of them)
using the next `n` elements? -/
def go (K L : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, c => decide (K ≤ c)
  | n + 1, i, m, c => decide (K ≤ c + (n + 1)) &&
      ((okAux L m i i && go K L n (i + 1) (m ||| 2 ^ i) (c + 1)) || go K L n (i + 1) m c)

def mk (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if f i then mk f i ||| 2 ^ i else mk f i

def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => cnt f i + if f i then 1 else 0

theorem testBit_mk (f : Nat → Bool) (i j : Nat) :
    (mk f i).testBit j = (decide (j < i) && f j) := by
  induction i with
  | zero => simp [mk]
  | succ i ih =>
    by_cases hf : f i <;> by_cases hj : j = i
    · subst hj; simp [mk, hf]
    · simp only [mk, hf, if_true, Nat.testBit_lor, Nat.testBit_two_pow, ih]
      by_cases h : j < i <;> simp [h, Ne.symm hj] <;> omega
    · subst hj; simp [mk, hf, ih]
    · rw [mk, if_neg hf, ih]
      by_cases h : j < i <;> simp [h] <;> omega

theorem hasAP_bits (m i d : Nat) : ∀ k, hasAP m i d k = true →
    ∀ t, 1 ≤ t → t ≤ k → m.testBit (i - t * d) = true := by
  intro k
  induction k with
  | zero => intro _ t h1 h2; omega
  | succ k ih =>
    intro h t h1 h2
    simp only [hasAP, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge t (k + 1) with ht | ht
    · exact ih h.2 t h1 (by omega)
    · obtain rfl : t = k + 1 := by omega
      exact h.1

theorem okAux_true (L m i : Nat) : ∀ k,
    (∀ d, 1 ≤ d → d ≤ k → (L - 1) * d ≤ i → hasAP m i d (L - 1) = false) →
    okAux L m i k = true := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [okAux, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_le]
    refine ⟨?_, ih fun d h1 h2 h3 => h d h1 (by omega) h3⟩
    by_cases hd : (L - 1) * (k + 1) ≤ i
    · exact Or.inr (h (k + 1) (by omega) le_rfl hd)
    · exact Or.inl (by omega)

theorem cnt_le (f : Nat → Bool) (i : Nat) : ∀ n, cnt f (i + n) ≤ cnt f i + n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, cnt]
    split <;> omega

/-- Completeness: an `L`-AP-free `f` on `[0,N)` with `K` elements makes `go` return `true`. -/
theorem go_complete (N K L : Nat) (f : Nat → Bool)
    (hfree : ∀ i d, 1 ≤ d → (L - 1) * d ≤ i → i < N → (∀ t, t ≤ L - 1 → f (i - t * d) = true) →
      False)
    (hK : K ≤ cnt f N) : go K L N 0 0 0 = true := by
  have key : ∀ n i, i + n = N → go K L n i (mk f i) (cnt f i) = true := by
    intro n
    induction n with
    | zero => intro i hi; subst hi; simpa [go] using hK
    | succ n ih =>
      intro i hi
      have hle := cnt_le f i (n + 1)
      rw [hi] at hle
      simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have hnext := ih (i + 1) (by omega)
      by_cases hf : f i = true
      · left
        refine ⟨okAux_true L _ i i fun d h1 _ h3 => ?_, ?_⟩
        · by_contra hne
          simp only [Bool.not_eq_false] at hne
          refine hfree i d h1 h3 (by omega) fun t ht => ?_
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · simpa using hf
          · have hb := hasAP_bits _ i d _ hne t htpos ht
            rw [testBit_mk, Bool.and_eq_true] at hb
            exact hb.2
        · simpa [mk, cnt, hf] using hnext
      · right
        simpa [mk, cnt, hf] using hnext
  simpa [mk, cnt] using key N 0 (by omega)

end APSearch

open APSearch

theorem go_13_4_20 : go 13 4 20 0 0 0 = false := by decide +kernel

theorem solution (A : Finset (Fin 20)) (hA : 13 ≤ A.card) :
    ∃ (a d : ℕ) (_ : 1 ≤ d) (_ : a + 3 * d < 20),
      ∀ j : Fin 4,
        ∃ hlt : a + j.val * d < 20, ⟨a + j.val * d, hlt⟩ ∈ A := by
  classical
  by_contra hno
  let f : Nat → Bool := fun j => decide (∃ h : j < 20, (⟨j, h⟩ : Fin 20) ∈ A)
  have hcnt : ∀ n, cnt f n = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cnt, ih, Finset.sum_range_succ]
  have hK : 13 ≤ cnt f 20 := by
    rw [hcnt, ← Fin.sum_univ_eq_sum_range (fun j => if f j then 1 else 0) 20]
    have : (∑ x : Fin 20, if f x.val then 1 else 0) = A.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext x; simp [f]
    omega
  have hfree : ∀ i d, 1 ≤ d → (4 - 1) * d ≤ i → i < 20 →
      (∀ t, t ≤ 4 - 1 → f (i - t * d) = true) → False := by
    intro i d h1 h3 hi hall
    apply hno
    refine ⟨i - 3 * d, d, h1, by omega, fun j => ?_⟩
    have hj := hall (3 - j.val) (by omega)
    simp only [f, decide_eq_true_eq] at hj
    obtain ⟨h, hmem⟩ := hj
    have he : i - (3 - j.val) * d = i - 3 * d + j.val * d := by
      have := j.isLt
      interval_cases (j.val) <;> omega
    refine ⟨by omega, ?_⟩
    rw [show (⟨i - 3 * d + j.val * d, by omega⟩ : Fin 20) = ⟨i - (3 - j.val) * d, h⟩ from
      Fin.ext he.symm]
    exact hmem
  have := go_complete 20 13 4 f hfree hK
  rw [go_13_4_20] at this
  exact Bool.false_ne_true this
