-- Prove2me | solution 1 for CollectiveDFS.partial_casimir_commute
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:05:15.660474+00:00
-- url     : https://prove2.me/submissions/00cc9c9c-cef9-4158-97e5-ba8ebb69ac51

import Mathlib
import Definitions.hex_49.hex_5c.Def_CollectiveDFS_partialS

open QAlgorithms CollectiveDFS

namespace PCC

variable {n : ℕ}

lemma onWire_mul_ne (i j : Fin n) (hij : i ≠ j) (A B : Matrix Bool Bool ℂ) (x y : Qubits n) :
    (onWire i A * onWire j B) x y =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then A (x i) (y i) * B (x j) (y j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · simp only [onWire, Matrix.of_apply]
    have e1 : ∀ k, k ≠ i → x k = Function.update x i (y i) k := fun k hk => by
      rw [Function.update_of_ne hk]
    rw [if_pos e1, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos h, if_pos]
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]; exact h k hki hk
    · rw [if_neg h, if_neg, mul_zero]
      intro h2; apply h; intro k hki hkj
      have := h2 k hkj; rwa [Function.update_of_ne hki] at this
  · intro z _ hz
    simp only [onWire, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hz; funext k
      by_cases hki : k = i
      · subst hki; rw [Function.update_self]; exact h2 k hij
      · rw [Function.update_of_ne hki]; exact (h1 k hki).symm
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma onWire_mul_same (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  have hinj : Function.Injective (fun b : Bool => Function.update x i b) := by
    intro b b' h; simpa using congrFun h i
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
    (fun b : Bool => Function.update x i b)))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [onWire, Matrix.of_apply]
    have e1 : ∀ b, ∀ k, k ≠ i → x k = Function.update x i b k := fun b k hk => by
      rw [Function.update_of_ne hk]
    simp only [if_pos (e1 _), Function.update_self]
    by_cases h : ∀ k, k ≠ i → x k = y k
    · rw [if_pos h, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos]
      intro k hk; rw [Function.update_of_ne hk]; exact h k hk
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, mul_zero]
      intro h2; apply h; intro k hk
      have := h2 k hk; rwa [Function.update_of_ne hk] at this
  · intro z _ hz
    simp only [onWire, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1; apply hz
    refine Finset.mem_image.2 ⟨z i, Finset.mem_univ _, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki]; exact h1 k hki

lemma onWire_commute (i j : Fin n) (hij : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (onWire i A) (onWire j B) := by
  show onWire i A * onWire j B = onWire j B * onWire i A
  ext x y
  rw [onWire_mul_ne i j hij, onWire_mul_ne j i (Ne.symm hij)]
  have : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k a b => h k b a, fun h k a b => h k b a⟩
  simp only [this, mul_comm]

lemma onWire_sub (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i (A - B) = onWire i A - onWire i B := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma onWire_smul (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    onWire i (c • A) = c • onWire i A := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

def T (s : Finset (Fin n)) (α : Fin 3) : Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ i ∈ s, onWire i (pauli α)

lemma T_comm (s : Finset (Fin n)) (α β : Fin 3) :
    T s α * T s β - T s β * T s α =
      ∑ i ∈ s, onWire i (pauli α * pauli β - pauli β * pauli α) := by
  unfold T
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := s) (t := s)
    (f := fun i j => onWire i (pauli β) * onWire j (pauli α))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [onWire_sub, onWire_mul_same, onWire_mul_same]
  · intro j _ hji
    rw [(onWire_commute i j (Ne.symm hji) _ _).eq, sub_self]
  · intro h; exact absurd hi h

lemma pauli01 : pauli 0 * pauli 1 - pauli 1 * pauli 0 = (2 * Complex.I) • pauli 2 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

lemma pauli12 : pauli 1 * pauli 2 - pauli 2 * pauli 1 = (2 * Complex.I) • pauli 0 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

lemma pauli20 : pauli 2 * pauli 0 - pauli 0 * pauli 2 = (2 * Complex.I) • pauli 1 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq]

lemma T_rel (s : Finset (Fin n)) (α β γ : Fin 3)
    (h : pauli α * pauli β - pauli β * pauli α = (2 * Complex.I) • pauli γ) :
    T s α * T s β - T s β * T s α = (2 * Complex.I) • T s γ := by
  rw [T_comm, h, T, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_smul _ _ _

lemma cas_comm {X Y Z : Matrix (Qubits n) (Qubits n) ℂ} (c : ℂ)
    (h1 : X * Y - Y * X = c • Z) (h3 : Z * X - X * Z = c • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  show (X ^ 2 + Y ^ 2 + Z ^ 2) * X = X * (X ^ 2 + Y ^ 2 + Z ^ 2)
  rw [← sub_eq_zero]
  have key : (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2) =
      -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) + (Z * (Z * X - X * Z) + (Z * X - X * Z) * Z) := by
    noncomm_ring
  rw [key, h1, h3]
  simp only [mul_smul_comm, smul_mul_assoc]
  abel

def cas (s : Finset (Fin n)) : Matrix (Qubits n) (Qubits n) ℂ := ∑ α : Fin 3, T s α ^ 2

lemma cas_T (s : Finset (Fin n)) (β : Fin 3) : Commute (cas s) (T s β) := by
  have h01 := T_rel s 0 1 2 pauli01
  have h12 := T_rel s 1 2 0 pauli12
  have h20 := T_rel s 2 0 1 pauli20
  fin_cases β
  · have e : cas s = T s 0 ^ 2 + T s 1 ^ 2 + T s 2 ^ 2 := by
      simp [cas, Fin.sum_univ_three]
    rw [e]; exact cas_comm _ h01 h20
  · have e : cas s = T s 1 ^ 2 + T s 2 ^ 2 + T s 0 ^ 2 := by
      simp [cas, Fin.sum_univ_three]; abel
    rw [e]; exact cas_comm _ h12 h01
  · have e : cas s = T s 2 ^ 2 + T s 0 ^ 2 + T s 1 ^ 2 := by
      simp [cas, Fin.sum_univ_three]; abel
    rw [e]; exact cas_comm _ h20 h12

lemma T_disj (s t : Finset (Fin n)) (hst : Disjoint s t) (α β : Fin 3) :
    Commute (T s α) (T t β) :=
  Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj =>
    onWire_commute i j (fun h => Finset.disjoint_left.1 hst hi (h ▸ hj)) _ _

lemma cas_disj (s t : Finset (Fin n)) (hst : Disjoint s t) (β : Fin 3) :
    Commute (cas s) (T t β) :=
  Commute.sum_left _ _ _ fun α _ => (T_disj s t hst α β).pow_left 2

end PCC

open PCC in
theorem solution (n k l : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l)
    (hln : l ≤ n) :
    Commute (∑ α : Fin 3, CollectiveDFS.partialS n k α ^ 2)
      (∑ α : Fin 3, CollectiveDFS.partialS n l α ^ 2) := by
  wlog hkl : k ≤ l generalizing k l
  · exact (this l k hl hln hk hkn (by omega)).symm
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  set t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ) ∧ (i : ℕ) < l)
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]; intro i hi hi'
    simp only [s, t, Finset.mem_filter] at hi hi'; omega
  have hS : ∀ α, CollectiveDFS.partialS n l α = T s α + T t α := by
    intro α
    rw [T, T, ← Finset.sum_union hst]
    unfold CollectiveDFS.partialS
    congr 1; ext i; simp only [s, t, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and]; omega
  have hk' : (∑ α : Fin 3, CollectiveDFS.partialS n k α ^ 2) = cas s := rfl
  rw [hk']
  refine Commute.sum_right _ _ _ fun α _ => Commute.pow_right ?_ 2
  rw [hS]
  exact (cas_T s α).add_right (cas_disj s t hst α)
