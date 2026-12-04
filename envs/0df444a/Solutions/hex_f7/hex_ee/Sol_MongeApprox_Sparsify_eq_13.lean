-- Prove2me | solution 1 for MongeApprox.Sparsify.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:53:58.923286+00:00
-- url     : https://prove2.me/submissions/6d5a4f8f-ae96-408d-9898-010d1f796eec

import Mathlib
import Definitions.hex_91.hex_29.Def_MongeApprox_Sparsify_Monge
import Definitions.hex_99.hex_39.Def_MongeApprox_Sparsify_Quadrant

open MongeApprox.Sparsify

lemma eq13_mass_ie (μ : ℤ × ℤ → ℝ) (hfin : (Function.support μ).Finite) (i j : ℤ) :
    mass μ (Q i (j + 1)) + mass μ (Q (i + 1) j) - mass μ (Q i j) - mass μ (Q (i + 1) (j + 1))
      = μ (i, j) := by
  set C : Set (ℤ × ℤ) := {z | i ≤ z.1 ∧ z.2 = j}
  set C' : Set (ℤ × ℤ) := {z | i + 1 ≤ z.1 ∧ z.2 = j}
  have h1 : Q i (j + 1) = Q i j ∪ C := by
    ext z; simp only [Q, C, Set.mem_ofPred_eq, Set.mem_union]; omega
  have h2 : Q (i + 1) (j + 1) = Q (i + 1) j ∪ C' := by
    ext z; simp only [Q, C', Set.mem_ofPred_eq, Set.mem_union]; omega
  have h3 : C = {(i, j)} ∪ C' := by
    ext z; simp only [C, C', Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Prod.ext_iff]; omega
  have fin : ∀ s : Set (ℤ × ℤ), (s ∩ Function.support μ).Finite := fun s => hfin.inter_of_right s
  have e1 : mass μ (Q i (j + 1)) = mass μ (Q i j) + mass μ C := by
    rw [h1]; unfold mass
    exact finsum_mem_union' (by
      rw [Set.disjoint_left]; intro z hz hz'; simp only [Q, C, Set.mem_ofPred_eq] at hz hz'; omega)
      (fin _) (fin _)
  have e2 : mass μ (Q (i + 1) (j + 1)) = mass μ (Q (i + 1) j) + mass μ C' := by
    rw [h2]; unfold mass
    exact finsum_mem_union' (by
      rw [Set.disjoint_left]; intro z hz hz'; simp only [Q, C', Set.mem_ofPred_eq] at hz hz'; omega)
      (fin _) (fin _)
  have e3 : mass μ C = μ (i, j) + mass μ C' := by
    rw [h3]; unfold mass
    rw [finsum_mem_union' (by
      rw [Set.disjoint_left]; intro z hz hz'
      rw [Set.mem_singleton_iff] at hz; subst hz
      simp only [C', Set.mem_ofPred_eq] at hz'; omega)
      (fin _) (fin _), finsum_mem_singleton]
  rw [e1, e2, e3]; ring

lemma eq13_mass_zero (μ : ℤ × ℤ → ℝ) (S : Set (ℤ × ℤ)) (h : ∀ z ∈ S, μ z = 0) :
    mass μ S = 0 := by
  unfold mass
  exact finsum_mem_eq_zero_of_forall_eq_zero h

lemma eq13_fin (μ : ℤ × ℤ → ℝ) (P R : ℕ)
    (h : ∀ z, μ z ≠ 0 → 0 ≤ z.1 ∧ z.1 < P ∧ 0 ≤ z.2 ∧ z.2 < R) :
    (Function.support μ).Finite := by
  apply ((Finset.Ico (0 : ℤ) P ×ˢ Finset.Ico (0 : ℤ) R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).toFinite.subset
  intro z hz
  have := h z hz
  simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Set.mem_Ico]
  omega

theorem solution {p q : ℕ} :
    (∀ A : Matrix (Fin p) (Fin q) ℝ, IsSimple A →
      ∀ (i : Fin p) (j : Fin q), A i j = mass (densityZ A) (Q (i : ℤ) (j : ℤ))) ∧
    (∀ μ : Matrix (Fin (p - 1)) (Fin (q - 1)) ℝ, (∀ a b, 0 ≤ μ a b) →
      let μZ : ℤ × ℤ → ℝ := fun z =>
        if h : 0 ≤ z.1 ∧ z.1 < ((p - 1 : ℕ) : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < ((q - 1 : ℕ) : ℤ) then
          μ ⟨z.1.toNat, by omega⟩ ⟨z.2.toNat, by omega⟩
        else 0
      let B : Matrix (Fin p) (Fin q) ℝ := fun i j => mass μZ (Q (i : ℤ) (j : ℤ))
      IsSimple B ∧ ∀ (a : Fin (p - 1)) (b : Fin (q - 1)), density B a b = μ a b) := by
  constructor
  · intro A hA
    have hfin : (Function.support (densityZ A)).Finite := by
      apply eq13_fin _ (p - 1) (q - 1)
      intro z hz
      by_contra hc
      apply hz
      unfold densityZ density
      split_ifs with h1 h2 <;> first | rfl | omega
    set G : ℕ → ℕ → ℝ := fun i j =>
      if h : i < p ∧ j < q then A ⟨i, h.1⟩ ⟨j, h.2⟩ - mass (densityZ A) (Q i j) else 0 with hG
    have hbot : ∀ j, G (p - 1) j = 0 := by
      intro j
      simp only [hG]
      split_ifs with h
      · rw [hA.2.1 _ _ (by simp; omega), eq13_mass_zero]
        · ring
        intro z hz
        simp only [Q, Set.mem_ofPred_eq] at hz
        unfold densityZ density
        split_ifs with h1 h2 <;> first | rfl | omega
      · rfl
    have hleft : ∀ i, G i 0 = 0 := by
      intro i
      simp only [hG]
      split_ifs with h
      · rw [hA.2.2 _ _ rfl, eq13_mass_zero]
        · ring
        intro z hz
        simp only [Q, Set.mem_ofPred_eq] at hz
        unfold densityZ
        rw [if_neg]
        push_cast at hz
        omega
      · rfl
    have hstep : ∀ i j : ℕ, i + 1 < p → j + 1 < q →
        G i (j + 1) = G i j + G (i + 1) (j + 1) - G (i + 1) j := by
      intro i j hi hj
      have hie := eq13_mass_ie (densityZ A) hfin i j
      have hd : densityZ A ((i : ℤ), (j : ℤ)) = density A i j := by
        simp [densityZ]
      rw [hd] at hie
      simp only [density, dif_pos (And.intro hi hj)] at hie
      simp only [hG, dif_pos (And.intro (show i < p by omega) hj),
        dif_pos (And.intro (show i < p by omega) (show j < q by omega)),
        dif_pos (And.intro hi hj), dif_pos (And.intro hi (show j < q by omega))]
      push_cast at hie ⊢
      linarith
    have hall : ∀ j, j < q → ∀ i, i < p → G i j = 0 := by
      intro j
      induction j with
      | zero => intro _ i _; exact hleft i
      | succ j ih =>
        intro hj
        have key : ∀ k i, i + k = p - 1 → G i (j + 1) = 0 := by
          intro k
          induction k with
          | zero => intro i hi; rw [show i = p - 1 by omega]; exact hbot _
          | succ k ihk =>
            intro i hi
            rw [hstep i j (by omega) hj, ih (by omega) i (by omega),
              ihk (i + 1) (by omega), ih (by omega) (i + 1) (by omega)]
            ring
        intro i hi
        exact key (p - 1 - i) i (by omega)
    intro i j
    have := hall j j.2 i i.2
    simp only [hG, dif_pos (And.intro i.2 j.2)] at this
    linarith
  · intro μ hμ μZ B
    have hfin : (Function.support μZ).Finite := by
      apply eq13_fin μZ (p - 1) (q - 1)
      intro z hz
      by_contra hc
      exact hz (dif_neg hc)
    have hdens : ∀ a b : ℕ, a + 1 < p → b + 1 < q → density B a b = μZ (a, b) := by
      intro a b ha hb
      have := eq13_mass_ie μZ hfin a b
      simp only [density, dif_pos (And.intro ha hb), B]
      push_cast
      linarith
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b ha hb
      rw [hdens a b ha hb]
      simp only [μZ]
      split_ifs
      · exact hμ _ _
      · exact le_refl 0
    · intro i j hi
      apply eq13_mass_zero
      intro z hz
      simp only [Q, Set.mem_ofPred_eq] at hz
      simp only [μZ]
      rw [dif_neg]
      omega
    · intro i j hj
      apply eq13_mass_zero
      intro z hz
      simp only [Q, Set.mem_ofPred_eq] at hz
      simp only [μZ]
      rw [dif_neg]
      omega
    · intro a b
      rw [hdens a b (by omega) (by omega)]
      simp only [μZ]
      rw [dif_pos (by omega)]
      rfl
