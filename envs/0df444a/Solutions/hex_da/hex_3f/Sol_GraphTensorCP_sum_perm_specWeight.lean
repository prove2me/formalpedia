-- Prove2me | solution 1 for GraphTensorCP_sum_perm_specWeight
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T03:58:41.745219+00:00
-- url     : https://prove2.me/submissions/7c30fde3-ffba-4842-be05-ff84614c9fa4

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile

universe u
open GraphTensorCP

private lemma edgeDim_symm {n : ℕ} (i j : Fin n) (q : ℕ) :
    edgeDim i j q = edgeDim j i q := by
  funext a b
  simp only [edgeDim, or_comm]

private lemma specWeight_symm {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (φ : Spec K n hn) (i j : Fin n) :
    specWeight φ i j = specWeight φ j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [specWeight, if_neg hij, if_neg (Ne.symm hij), edgeTensor, edgeDim_symm i j 2]

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) {u v : Fin n} (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), specWeight φ (π u) (π v) =
      (n.factorial : ℝ) * tPhi φ := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn3
  set S : Fin n → Fin n → ℝ :=
    fun a b => ∑ π : Equiv.Perm (Fin n), specWeight φ (π a) (π b)
  have hS_const : ∀ {a b : Fin n}, a ≠ b → S a b = S u v := by
    intro a b hab
    let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a u
    have hb₁_ne : τ₁ b ≠ u := by
      intro h
      exact hab (τ₁.injective ((Equiv.swap_apply_left a u).trans h.symm))
    let τ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ b) v * τ₁
    have hτa : τ a = u := by
      simp only [τ, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hb₁_ne.symm huv
    have hτb : τ b = v := by
      simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    dsimp [S]
    exact (Fintype.sum_equiv (Equiv.mulRight τ)
      (fun π => specWeight φ (π u) (π v))
      (fun π => specWeight φ (π a) (π b))
      fun π => by simp [Equiv.Perm.mul_apply, hτa, hτb]).symm
  let distPairs : Finset (Fin n × Fin n) := Finset.univ.offDiag
  let upperPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hcard_dist : distPairs.card = 2 * n.choose 2 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => rfl
      | succ m => simp [Nat.mul_succ]
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    rw [hmul, Nat.mul_div_cancel' hdiv]
  have hsum_dist_eq : ∑ p ∈ distPairs, S p.1 p.2 =
      ((2 * n.choose 2 : ℕ) : ℝ) * S u v := by
    have hcongr : ∑ p ∈ distPairs, S p.1 p.2 = ∑ _p ∈ distPairs, S u v :=
      Finset.sum_congr rfl fun p hp => hS_const (Finset.mem_offDiag.mp hp).2.2
    rw [hcongr, Finset.sum_const, hcard_dist, nsmul_eq_mul]
  let swapEmb : Fin n × Fin n ↪ Fin n × Fin n := ⟨Prod.swap, Prod.swap_injective⟩
  have hunion : distPairs = upperPairs ∪ upperPairs.map swapEmb := by
    ext ⟨a, b⟩
    simp only [distPairs, upperPairs, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter, Finset.mem_map, swapEmb,
      Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨fun _ => Or.inl hlt, fun _ => hlt.ne⟩
    · simp
    · exact ⟨fun _ => Or.inr ⟨b, a, hgt, rfl, rfl⟩, fun _ => hgt.ne'⟩
  have hdisj : Disjoint upperPairs (upperPairs.map swapEmb) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨c, d⟩, hcd, hswap⟩ := Finset.mem_map.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hcd).2
  have hsum_dist_swap : ∑ p ∈ distPairs, S p.1 p.2 =
      (n.factorial : ℝ) * (2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2) := by
    dsimp [S]
    rw [Finset.sum_comm]
    have hper_π : ∀ π : Equiv.Perm (Fin n),
        ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          2 * ∑ p ∈ upperPairs, specWeight φ p.1 p.2 := by
      intro π
      let permPair : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr π π
      have hmap_dist : distPairs.map permPair.toEmbedding = distPairs := by
        ext ⟨a, b⟩
        simp only [distPairs, Finset.mem_map, Equiv.toEmbedding_apply, permPair,
          Equiv.prodCongr_apply, Prod.map_apply, Finset.mem_offDiag, Finset.mem_univ,
          true_and, Prod.exists, Prod.mk.injEq]
        exact ⟨by rintro ⟨x, y, hxy, rfl, rfl⟩; exact π.injective.ne hxy,
          fun hab => ⟨π.symm a, π.symm b, π.symm.injective.ne hab, by simp, by simp⟩⟩
      have h1 : ∑ p ∈ distPairs, specWeight φ (π p.1) (π p.2) =
          ∑ q ∈ distPairs, specWeight φ q.1 q.2 := by
        conv_rhs => rw [← hmap_dist, Finset.sum_map]
        rfl
      rw [h1, hunion, Finset.sum_union hdisj, Finset.sum_map]
      have hsym_sum : ∑ p ∈ upperPairs, specWeight φ (swapEmb p).1 (swapEmb p).2 =
          ∑ p ∈ upperPairs, specWeight φ p.1 p.2 :=
        Finset.sum_congr rfl fun p _ => specWeight_symm φ p.2 p.1
      rw [hsym_sum, two_mul]
    simp_rw [hper_π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hupper_eq : ∑ p ∈ upperPairs, specWeight φ p.1 p.2 =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then specWeight φ i j else 0 := by
    dsimp [upperPairs]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hm_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn2
  have heq := hsum_dist_eq.symm.trans hsum_dist_swap
  dsimp [tPhi]
  rw [← hupper_eq]
  push_cast at heq
  change (2 : ℝ) * (n.choose 2 : ℝ) * S u v = _ at heq
  change S u v = _
  field_simp [hm_pos.ne']
  linarith
