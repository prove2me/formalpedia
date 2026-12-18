-- Prove2me | solution 1 for DelegUnique.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:21:25.884092+00:00
-- url     : https://prove2.me/submissions/4aa6d896-8714-4a72-9fe0-c9d9bb334c48

import Mathlib
namespace DelegUnique

/-- **Lemma C.1** (arXiv:2602.21470v1, p. 39). Let `k_1, …, k_m ≥ 2` be integers with
`∏_{i=1}^m k_i ≤ 1 + ∑_{i=1}^m k_i`. Then `m ≤ 2`, and if `m = 2` then `{k_1, k_2}` is `{2, 2}` or
`{2, 3}` (stated for any two distinct indices). -/
theorem _root_.solution (m : ℕ) (k : Fin m → ℕ) (hk : ∀ i, 2 ≤ k i)
    (h : ∏ i, k i ≤ 1 + ∑ i, k i) :
    m ≤ 2 ∧ ∀ i j : Fin m, i ≠ j →
      (k i = 2 ∧ k j = 2) ∨ (k i = 2 ∧ k j = 3) ∨ (k i = 3 ∧ k j = 2) := by
  have hge3 : ∀ (n : ℕ) (a : Fin n → ℕ), 3 ≤ n → (∀ i, 2 ≤ a i) → 1 + ∑ i, a i < ∏ i, a i := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro a hn ha
      by_cases h3 : n = 2
      · subst h3
        rw [Fin.prod_univ_three, Fin.sum_univ_three]
        have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
        have h01 : a 0 + a 1 ≤ a 0 * a 1 := by nlinarith
        nlinarith
      · have hn3 : 3 ≤ n := by omega
        have hprev := ih (fun i => a i.castSucc) hn3 (fun i => ha i.castSucc)
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
        have hlast := ha (Fin.last n)
        have hP2 : 2 ≤ ∏ i : Fin n, a i.castSucc := by
          have : ∏ i : Fin n, (2 : ℕ) ≤ ∏ i : Fin n, a i.castSucc :=
            Finset.prod_le_prod' fun i _ => ha i.castSucc
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
          have : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        nlinarith
  have hm : m ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have := hge3 m k (by omega) hk
    omega
  refine ⟨hm, ?_⟩
  intro i j hij
  have hm2 : m = 2 := by
    have hcard : 2 ≤ Fintype.card (Fin m) := by
      have : ({i, j} : Finset (Fin m)).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hij, Finset.card_univ] at this
      exact this
    rw [Fintype.card_fin] at hcard
    omega
  have huniv : (Finset.univ : Finset (Fin m)) = {i, j} := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin, hm2]
  have hprod : ∏ x : Fin m, k x = k i * k j := by
    rw [huniv, Finset.prod_pair hij]
  have hsum : ∑ x : Fin m, k x = k i + k j := by
    rw [huniv, Finset.sum_pair hij]
  rw [hprod, hsum] at h
  have hi := hk i
  have hj := hk j
  have hle : k i ≤ 3 ∧ k j ≤ 3 := by
    constructor <;> nlinarith
  have hnot33 : ¬ (k i = 3 ∧ k j = 3) := by
    intro ⟨h1, h2⟩; rw [h1, h2] at h; omega
  omega

end DelegUnique

