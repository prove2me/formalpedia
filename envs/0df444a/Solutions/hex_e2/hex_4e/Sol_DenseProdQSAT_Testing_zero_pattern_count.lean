-- Prove2me | solution 1 for DenseProdQSAT.Testing.zero_pattern_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:46:55.618841+00:00
-- url     : https://prove2.me/submissions/db6c759f-ab1b-4cab-9dc4-907d3587e9eb

import Mathlib

set_option autoImplicit false

namespace DenseProdQSAT.Testing.ZP

open MvPolynomial

/-- The number of monomials of total degree at most `m` in `r` variables is at most
`C(m + r, r)`: embed them into monomials of degree exactly `m` in `r + 1` variables. -/
lemma card_monomials_le (r m : ℕ) :
    Nat.card {n : Fin r →₀ ℕ | (n.sum fun _ e => e) ≤ m} ≤ (m + r).choose r := by
  classical
  let T := (Finset.univ : Finset (Fin (r + 1))).finsuppAntidiag m
  have hT : T.card = (m + r).choose r := by
    simp only [T]
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    rw [show r + 1 + m - 1 = m + r by omega, Nat.choose_symm_add]
  let φ : {n : Fin r →₀ ℕ | (n.sum fun _ e => e) ≤ m} → T := fun n =>
    ⟨Finsupp.equivFunOnFinite.symm
      (Fin.cons (m - n.1.sum (fun _ e => e)) (fun i => n.1 i)), by
      simp only [T, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
      have hn := n.2
      simp only [Set.mem_ofPred_eq] at hn
      rw [Fin.sum_univ_succ]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hn ⊢
      omega⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    ext i
    have := congrArg (fun x : T => (x.1 : Fin (r + 1) →₀ ℕ) i.succ) hab
    simpa [φ] using this
  calc Nat.card {n : Fin r →₀ ℕ | (n.sum fun _ e => e) ≤ m} ≤ Nat.card T :=
        Nat.card_le_card_of_injective φ hφ
    _ = (m + r).choose r := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT]

lemma finrank_restrictTotalDegree_le {K : Type} [Field K] (r m : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin r) K m) ≤ (m + r).choose r := by
  show Module.finrank K (restrictSupport K _) ≤ _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  exact card_monomials_le r m

lemma choose_add_le_pow (a r : ℕ) : (a + r).choose r ≤ (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.add_one_mul_choose_eq (a + r) r
    -- (a+r+1) * C(a+r, r) = C(a+r+1, r+1) * (r+1)
    have h2 : (a + (r + 1)).choose (r + 1) * (r + 1) ≤ (a + 1) ^ (r + 1) * (r + 1) := by
      rw [show a + (r + 1) = a + r + 1 by omega, ← h, pow_succ]
      calc (a + r + 1) * (a + r).choose r ≤ (a + r + 1) * (a + 1) ^ r :=
            Nat.mul_le_mul_left _ ih
        _ ≤ ((a + 1) * (r + 1)) * (a + 1) ^ r := by
            apply Nat.mul_le_mul_right; nlinarith
        _ = (a + 1) ^ r * (a + 1) * (r + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos r)

section Main

variable {K : Type} [Field K] (r s D : ℕ) (p : Fin s → MvPolynomial (Fin r) K)

/-- The zero pattern of the sequence at a point. -/
def pat (x : Fin r → K) : Fin s → Prop := fun j => MvPolynomial.eval x (p j) = 0

lemma main_bound (hp : ∀ j, (p j).totalDegree ≤ D) :
    (Set.range (pat r s p)).ncard ≤ (s * D + r).choose r := by
  classical
  set P := Set.range (pat r s p) with hP
  have hu : ∀ σ : P, ∃ x, pat r s p x = σ.1 := fun σ => σ.2
  let u : P → (Fin r → K) := fun σ => Classical.choose (hu σ)
  have hu' : ∀ σ : P, pat r s p (u σ) = σ.1 := fun σ => Classical.choose_spec (hu σ)
  -- nonzero index set
  let nz : P → Finset (Fin s) := fun σ => Finset.univ.filter (fun j => ¬ σ.1 j)
  let g : P → MvPolynomial (Fin r) K := fun σ => ∏ j ∈ nz σ, p j
  have hev : ∀ σ τ : P, MvPolynomial.eval (u τ) (g σ) ≠ 0 ↔ nz σ ⊆ nz τ := by
    intro σ τ
    simp only [g, map_prod]
    rw [Finset.prod_ne_zero_iff]
    constructor
    · intro h j hj
      have := h j hj
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hu' τ]
      exact this
    · intro h j hj
      have := h hj
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [← hu' τ] at this
      exact this
  have hinj : ∀ σ τ : P, nz σ = nz τ → σ = τ := by
    intro σ τ h
    apply Subtype.ext
    funext j
    apply propext
    have := congrArg (fun S => j ∈ S) h
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    tauto
  have hdeg : ∀ σ : P, g σ ∈ restrictTotalDegree (Fin r) K (s * D) := by
    intro σ
    rw [mem_restrictTotalDegree]
    calc (g σ).totalDegree ≤ ∑ j ∈ nz σ, (p j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ nz σ, D := Finset.sum_le_sum (fun j _ => hp j)
      _ = (nz σ).card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s * D := by
          apply Nat.mul_le_mul_right
          calc (nz σ).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
            _ = s := by simp
  have hli : LinearIndependent K g := by
    rw [linearIndependent_iff']
    intro S c hsum
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hiS, hci⟩ := hcon
    have hne : (S.filter (fun σ => c σ ≠ 0)).Nonempty := ⟨i, by simp [hiS, hci]⟩
    obtain ⟨σ₀, hσ₀, hmin⟩ := Finset.exists_min_image _ (fun σ => (nz σ).card) hne
    rw [Finset.mem_filter] at hσ₀
    have h0 := congrArg (MvPolynomial.eval (u σ₀)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single σ₀] at h0
    · rw [smul_eval] at h0
      have hg0 : MvPolynomial.eval (u σ₀) (g σ₀) ≠ 0 := (hev σ₀ σ₀).mpr subset_rfl
      exact hσ₀.2 ((mul_eq_zero.mp h0).resolve_right hg0)
    · intro σ hσ hne'
      rw [smul_eval]
      by_cases hc : c σ = 0
      · rw [hc, zero_mul]
      · have : MvPolynomial.eval (u σ₀) (g σ) = 0 := by
          by_contra hne2
          have hsub := (hev σ σ₀).mp hne2
          have hcard := hmin σ (by simp [hσ, hc])
          have heq := Finset.eq_of_subset_of_card_le hsub hcard
          exact hne' (hinj _ _ heq)
        rw [this, mul_zero]
    · intro h; exact absurd hσ₀.1 h
  let g' : P → restrictTotalDegree (Fin r) K (s * D) := fun σ => ⟨g σ, hdeg σ⟩
  have hli' : LinearIndependent K g' := by
    apply LinearIndependent.of_comp (restrictTotalDegree (Fin r) K (s * D)).subtype
    exact hli
  have hfin : Finite P := Set.toFinite _
  letI : Fintype P := Fintype.ofFinite P
  have h1 := hli'.fintype_card_le_finrank
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h1.trans (finrank_restrictTotalDegree_le r (s * D))

/-- Convenient corollary: at most `(sD + 1)^r` zero patterns. -/
lemma zero_pattern_count_pow (hp : ∀ j, (p j).totalDegree ≤ D) :
    (Set.range (fun x : Fin r → K => fun j : Fin s => MvPolynomial.eval x (p j) = 0)).ncard ≤
      (s * D + 1) ^ r :=
  (main_bound r s D p hp).trans (choose_add_le_pow _ _)

end Main

end DenseProdQSAT.Testing.ZP

open DenseProdQSAT.Testing.ZP in
theorem solution {K : Type} [Field K] (r s D : ℕ)
    (p : Fin s → MvPolynomial (Fin r) K) (hp : ∀ j, (p j).totalDegree ≤ D) :
    (Set.range (fun x : Fin r → K => fun j : Fin s => MvPolynomial.eval x (p j) = 0)).ncard ≤
      (s * D + r).choose r :=
  main_bound r s D p hp
