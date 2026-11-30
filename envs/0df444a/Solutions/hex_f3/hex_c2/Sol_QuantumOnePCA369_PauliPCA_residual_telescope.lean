-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.residual_telescope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:57:41.417134+00:00
-- url     : https://prove2.me/submissions/4e409b73-ac0c-4ca5-81f2-004222856279

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
lemma cons_apply_mk {j : ℕ} (b : ZMod 2) (y : Bits j) (m : ℕ) (hm : m < j + 1) :
    (Fin.cons b y : Bits (j + 1)) ⟨m, hm⟩ = if h : m = 0 then b else y ⟨m - 1, by omega⟩ := by
  cases m with
  | zero => rfl
  | succ m' =>
    rw [dif_neg (by omega)]
    exact Fin.cons_succ (α := fun _ => ZMod 2) b y ⟨m', by omega⟩
lemma join_child {n L L' j : ℕ} (hL : L' = L + 1) (hn : L + (j + 1) = n) (s : Bits L)
    (b : ZMod 2) (y : Bits j) :
    joinBits n s (Fin.cons b y : Bits (j + 1)) = joinBits n (childBits L' s b) y := by
  funext i
  have hi := i.isLt
  simp only [joinBits, childBits]
  by_cases h1 : i.val < L
  · rw [dif_pos h1, dif_pos (by omega), dif_pos h1]
  · rw [dif_neg h1, dif_pos (by omega), cons_apply_mk]
    by_cases h2 : i.val = L
    · rw [dif_pos (by omega), dif_pos (by omega), dif_neg h1]
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp; omega
lemma child_bij (L : ℕ) :
    Function.Bijective (fun p : Bits L × ZMod 2 => (childBits (L + 1) p.1 p.2 : Bits (L + 1))) := by
  constructor
  · rintro ⟨s, b⟩ ⟨s', b'⟩ h
    simp only at h
    have hb := congrFun h ⟨L, by omega⟩
    simp only [childBits, lt_irrefl, dif_neg, not_false_eq_true] at hb
    have hs : s = s' := by
      funext i
      have := congrFun h ⟨i.val, by omega⟩
      simpa [childBits, i.isLt] using this
    rw [hs, hb]
  · intro x
    refine ⟨(fun i => x ⟨i.val, by omega⟩, x ⟨L, by omega⟩), ?_⟩
    funext i
    simp only [childBits]
    split_ifs with h
    · rfl
    · congr 1; ext; simp; omega
lemma sum_child {β : Type} [AddCommMonoid β] {L L' : ℕ} (hL : L' = L + 1) (f : Bits L' → β) :
    ∑ x, f x = ∑ s : Bits L, (f (childBits L' s 0) + f (childBits L' s 1)) := by
  subst hL
  rw [← Fintype.sum_bijective _ (child_bij L) (fun p => f (childBits (L + 1) p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  exact Fin.sum_univ_two (fun c : Fin 2 => f (childBits (L + 1) s c))
lemma join_bij {ℓ m n : ℕ} (h : ℓ + m = n) :
    Function.Bijective (fun p : Bits ℓ × Bits m => (joinBits n p.1 p.2 : Bits n)) := by
  constructor
  · rintro ⟨s, y⟩ ⟨s', y'⟩ hj
    simp only at hj
    have hs : s = s' := by
      funext i
      have := congrFun hj ⟨i.val, by omega⟩
      simpa [joinBits, i.isLt] using this
    have hy : y = y' := by
      funext i
      have := congrFun hj ⟨ℓ + i.val, by omega⟩
      simpa [joinBits, i.isLt] using this
    rw [hs, hy]
  · intro x
    refine ⟨(fun i => x ⟨i.val, by omega⟩, fun i => x ⟨ℓ + i.val, by omega⟩), ?_⟩
    funext i
    simp only [joinBits]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; simp; omega
    · exfalso; omega
lemma sum_join {β : Type} [AddCommMonoid β] {ℓ m n : ℕ} (h : ℓ + m = n) (f : Bits n → β) :
    ∑ x, f x = ∑ s : Bits ℓ, ∑ y : Bits m, f (joinBits n s y) := by
  rw [← Fintype.sum_bijective _ (join_bij h) (fun p => f (joinBits n p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]
lemma sum_bits_succ {β : Type} [AddCommMonoid β] {J' : ℕ} (f : Bits (J' + 1) → β) :
    ∑ y, f y = ∑ t : Bits J', (f (Fin.cons 0 t) + f (Fin.cons 1 t)) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fin.sum_univ_two (fun c : Fin 2 => f (Fin.cons c t))
theorem headBit_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    headBit (Fin.cons c t : Bits (J' + 1)) = c := by
  unfold headBit
  rw [dif_pos (Nat.succ_pos _)]
  rfl
theorem tailBits_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    tailBits J' (Fin.cons c t : Bits (J' + 1)) = t := by
  funext i
  unfold tailBits
  rw [dif_pos (by omega)]
  rfl
def psub {n ℓ m : ℕ} (ψ : Bits n → ℂ) (s : Bits ℓ) : Bits m → ℂ := fun y => ψ (joinBits n s y)
lemma merge_col {j w : ℕ} (U0 U1 : Matrix (Bits j) (Fin w) ℂ) (x : Bits (j + 1) → ℂ)
    (c : Fin (2 * w)) :
    ((mergeU (J := j + 1) (J' := j) U0 U1)ᴴ *ᵥ x) c =
      if h : c.val < w then (U0ᴴ *ᵥ (fun y => x (Fin.cons 0 y))) ⟨c.val, h⟩
      else (U1ᴴ *ᵥ (fun y => x (Fin.cons 1 y))) ⟨c.val - w, by omega⟩ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [mulVec, dotProduct, conjTranspose_apply]
  rw [sum_bits_succ]
  by_cases h : c.val < w
  · rw [dif_pos h]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [mergeU, headBit_cons, tailBits_cons, h, h10]
  · rw [dif_neg h]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [mergeU, headBit_cons, tailBits_cons, h, h10]
lemma merge_norm {j w : ℕ} (U0 U1 : Matrix (Bits j) (Fin w) ℂ) (x : Bits (j + 1) → ℂ) :
    normSq2 ((mergeU (J := j + 1) (J' := j) U0 U1)ᴴ *ᵥ x) =
      normSq2 (U0ᴴ *ᵥ (fun y => x (Fin.cons 0 y))) + normSq2 (U1ᴴ *ᵥ (fun y => x (Fin.cons 1 y))) := by
  unfold normSq2
  simp_rw [merge_col]
  rw [← Fintype.sum_equiv (finCongr (two_mul w)).symm _ _ (fun _ => rfl), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [i.isLt]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
lemma norm_cons {j : ℕ} (x : Bits (j + 1) → ℂ) :
    normSq2 x = normSq2 (fun y => x (Fin.cons 0 y)) + normSq2 (fun y => x (Fin.cons 1 y)) := by
  unfold normSq2
  rw [sum_bits_succ, Finset.sum_add_distrib]
end QuantumOnePCA369.PauliPCA.DETaux
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.TELaux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.DETaux
theorem residual_telescope (r d : (ℓ : ℕ) → Bits ℓ → ℝ) (a L : ℕ) (ha : 1 ≤ a) (haL : a ≤ L)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ s : Bits ℓ,
      r ℓ s = r (ℓ + 1) (childBits (ℓ + 1) s 0) + r (ℓ + 1) (childBits (ℓ + 1) s 1) + d ℓ s)
    (hL : ∀ s : Bits L, r L s = 0) :
    ∑ s : Bits a, r a s = ∑ ℓ ∈ Finset.Ico a L, ∑ s : Bits ℓ, d ℓ s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le haL
  induction t generalizing a with
  | zero =>
    simp only [Nat.add_zero] at hL ⊢
    simp [hL]
  | succ t ih =>
    have hlt : a < a + (t + 1) := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have h1 : ∑ s : Bits a, r a s = ∑ s : Bits a,
        (r (a + 1) (childBits (a + 1) s 0) + r (a + 1) (childBits (a + 1) s 1)) +
          ∑ s : Bits a, d a s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => hrec a ha hlt s)
    have h2 : ∑ s : Bits a,
        (r (a + 1) (childBits (a + 1) s 0) + r (a + 1) (childBits (a + 1) s 1)) =
          ∑ x : Bits (a + 1), r (a + 1) x :=
      (sum_child (L := a) (L' := a + 1) rfl (r (a + 1))).symm
    have h3 := ih (a + 1) (by omega) (by omega) (by rw [show a + 1 + t = a + (t + 1) by omega]; exact hrec)
      (by rw [show a + 1 + t = a + (t + 1) by omega]; exact hL)
    rw [show a + 1 + t = a + (t + 1) by omega] at h3
    rw [h1, h2, h3, add_comm]
end QuantumOnePCA369.PauliPCA.TELaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ (r d : (ℓ : ℕ) → Bits ℓ → ℝ) (a L : ℕ), 1 ≤ a → a ≤ L →
      (∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ s : Bits ℓ,
        r ℓ s = r (ℓ + 1) (childBits (ℓ + 1) s 0) + r (ℓ + 1) (childBits (ℓ + 1) s 1) + d ℓ s) →
      (∀ s : Bits L, r L s = 0) →
      ∑ s : Bits a, r a s = ∑ ℓ ∈ Finset.Ico a L, ∑ s : Bits ℓ, d ℓ s := by
  intro r d a L ha haL hrec hL
  exact QuantumOnePCA369.PauliPCA.TELaux.residual_telescope r d a L ha haL hrec hL
