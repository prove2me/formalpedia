-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P12.ordered_reshuffling_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:16:56.646901+00:00
-- url     : https://prove2.me/submissions/338f8cd3-f842-49e1-84dd-32c3a36c6c6e

import Definitions.hex_09.hex_7e.Def_QAlgorithms_Papers_Independent_Extend50_P12
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open Matrix QAlgorithms.Papers.Independent.Extend50.P12

lemma fin_mk_eq {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := by subst h; rfl

/-- one reshuffle step on index pairs -/
def phiStep {d n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) (p : (Fin n → Fin d) × (Fin n → Fin d)) :
    (Fin n → Fin d) × (Fin n → Fin d) :=
  (Function.update p.1 ⟨n - 1, by omega⟩ (p.2 ⟨j.val, by omega⟩),
   Function.update p.2 ⟨j.val, by omega⟩ (p.1 ⟨n - 1, by omega⟩))

lemma foldl_eval {d n : ℕ} (hn : 2 ≤ n) (l : List (Fin (n - 1)))
    (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (x w : Fin n → Fin d) :
    (l.foldl (fun M j => reshuffleSites ⟨n - 1, by omega⟩ ⟨j.val, by omega⟩ M) P) x w =
      P (l.foldr (fun j p => phiStep hn j p) (x, w)).1 (l.foldr (fun j p => phiStep hn j p) (x, w)).2 := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    simp [reshuffleSites, phiStep]

def Xs {d n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 1) (x w : Fin n → Fin d) : Fin n → Fin d :=
  fun i => if i.val = n - 1 ∧ 0 < k then w ⟨k - 1, by omega⟩ else x i

def Ws {d n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x w : Fin n → Fin d) : Fin n → Fin d :=
  fun i => if i.val < k then (if i.val = 0 then x ⟨n - 1, by omega⟩ else w ⟨i.val - 1, by omega⟩)
    else w i

lemma prefix_state {d n : ℕ} (hn : 2 ≤ n) (x w : Fin n → Fin d) (k : ℕ) (hk : k ≤ n - 1) :
    ((List.finRange (n - 1)).take k).foldl (fun p j => phiStep hn j p) (x, w) =
      (Xs hn k hk x w, Ws hn k x w) := by
  induction k with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [Xs, Ws]
  | succ k ih =>
    rw [List.take_add_one, List.foldl_append, ih (by omega)]
    have hl : k < (List.finRange (n - 1)).length := by simp; omega
    rw [List.getElem?_eq_getElem hl]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, List.getElem_finRange]
    refine Prod.ext ?_ ?_ <;> funext i
    · simp only [phiStep, Xs, Ws, Function.update_apply]
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_mk]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; omega) | (congr 1; ext; simp only [Fin.val_mk] at *; omega) | (simp_all; done)
    · simp only [phiStep, Xs, Ws, Function.update_apply]
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_mk]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; omega) | (congr 1; ext; simp only [Fin.val_mk] at *; omega) | (simp_all; done)

attribute [local instance] Classical.propDecidable

def Cond {d n : ℕ} (hn : 2 ≤ n) (x w : Fin n → Fin d) : Prop :=
  (∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → x i = w ⟨i.val - 1, by omega⟩) ∧
    w ⟨n - 2, by omega⟩ = w ⟨n - 1, by omega⟩

lemma rhs_eval {d n : ℕ} (hn : 2 ≤ n) (A : LocalMatrix d) (x w : Fin n → Fin d) :
    orderedReshuffles n hn (leadingInput n (by omega) A) x w =
      A (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩) * if Cond hn x w then 1 else 0 := by
  unfold orderedReshuffles
  rw [foldl_eval hn, List.foldr_reverse]
  have ht : (List.finRange (n - 1)) = (List.finRange (n - 1)).take (n - 1) := by
    rw [List.take_of_length_le (by simp)]
  rw [ht, prefix_state hn x w (n - 1) le_rfl]
  simp only [leadingInput, embedLeading, tensorMatrices, Fin.prod_univ_one]
  have h0 : Xs hn (n - 1) le_rfl x w ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    simp [Xs]; omega
  have h1 : Ws hn (n - 1) x w ⟨0, by omega⟩ = x ⟨n - 1, by omega⟩ := by
    simp [Ws]; omega
  simp only [Matrix.cons_val_zero]
  rw [show (⟨(0 : Fin 1).val, by omega⟩ : Fin n) = ⟨0, by omega⟩ from rfl, h0, h1]
  congr 1
  have hc : (∀ i : Fin n, 1 ≤ i.val → Xs hn (n - 1) le_rfl x w i = Ws hn (n - 1) x w i) ↔
      Cond hn x w := by
    constructor
    · intro h
      refine ⟨fun i hi1 hi2 => ?_, ?_⟩
      · have := h i hi1
        simp only [Xs, Ws] at this
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at this
        exact this
      · have := h ⟨n - 1, by omega⟩ (by simp; omega)
        simp only [Xs, Ws] at this
        rw [if_pos (by simp; omega), if_neg (by simp)] at this
        rw [← this]; exact congrArg w (fin_mk_eq _ _ (by omega))
    · rintro ⟨hA, hB⟩ i hi
      simp only [Xs, Ws]
      by_cases hin : i.val = n - 1
      · rw [if_pos ⟨hin, by omega⟩, if_neg (by omega)]
        rw [congrArg w (fin_mk_eq _ (by omega : n - 2 < n) (by omega)), hB]
        exact congrArg w (Fin.ext hin.symm)
      · rw [if_neg (by tauto), if_pos (by omega), if_neg (by omega)]
        exact hA i hi (by omega)
  simp only [hc]

lemma sum_fin1 {α : Type*} [Fintype α] (f : (Fin 1 → α) → ℂ) :
    ∑ a, f a = ∑ i, f ![i] := by
  let e : α ≃ (Fin 1 → α) :=
    { toFun := fun p => ![p]
      invFun := fun a => a 0
      left_inv := fun p => by simp
      right_inv := fun a => by funext i; fin_cases i; rfl }
  rw [← e.sum_comp]
  rfl

lemma jw_val {d n : ℕ} (a : Fin 1 → Fin d) (y : Fin n → Fin d) (i : Fin (1 + n)) :
    joinWords a y i = if h : i.val = 0 then a 0 else y ⟨i.val - 1, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [joinWords]; exact congrArg a (Subsingleton.elim _ _)
  · simp [joinWords]

lemma finRotate_val (m : ℕ) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 = m then 0 else i.val + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last k
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; apply h; ext; simp; omega

lemma comp_symm_iff {α β : Type*} (σ : Equiv.Perm α) (f g : α → β) :
    f = g ∘ σ.symm ↔ ∀ k, f (σ k) = g k := by
  constructor
  · rintro rfl k; simp
  · intro h; funext i; simpa using h (σ.symm i)

def Yf {d n : ℕ} (hn : 0 < n) (y : Fin n → Fin d) (v : ℕ) : Fin d :=
  if h : v < n then y ⟨v, h⟩ else y ⟨0, hn⟩

lemma toY {d n : ℕ} (hn : 0 < n) (y : Fin n → Fin d) (v : ℕ) (h : v < n) :
    y ⟨v, h⟩ = Yf hn y v := by simp [Yf, h]

lemma jw_mk {d n : ℕ} (a : Fin d) (y : Fin n → Fin d) (v : ℕ) (hv : v < 1 + n) :
    joinWords ![a] y ⟨v, hv⟩ = if h : v = 0 then a else y ⟨v - 1, by omega⟩ := by
  rw [jw_val]; simp

lemma rot_mk (n v : ℕ) (hv : v < 1 + n) :
    finRotate (1 + n) ⟨v, hv⟩ = ⟨if v = n then 0 else v + 1, by split_ifs <;> omega⟩ := by
  ext; rw [finRotate_val]; simp only; split_ifs <;> omega

lemma mem_mk (n v : ℕ) (hv : v < 1 + n) (hn : n < 1 + n) :
    (⟨v, hv⟩ : Fin (1 + n)) ∈ ({⟨n, hn⟩} : Finset (Fin (1 + n))) ↔ v = n := by
  simp [Fin.ext_iff]

lemma key {d n : ℕ} (hn : 2 ≤ n) (a b : Fin d) (y z : Fin n → Fin d) :
    (∀ (k : Fin (1 + n)),
      (if (finRotate (1 + n)) k ∈ ({⟨n, by omega⟩} : Finset (Fin (1 + n)))
        then joinWords ![b] z ((finRotate (1 + n)) k)
        else joinWords ![a] y ((finRotate (1 + n)) k)) =
      if k ∈ ({⟨n, by omega⟩} : Finset (Fin (1 + n))) then joinWords ![a] y k else joinWords ![b] z k) ↔
    (a = y ⟨n - 1, by omega⟩ ∧ y ⟨0, by omega⟩ = b ∧ Cond hn y z) := by
  have hn0 : 0 < n := by omega
  simp only [Fin.forall_iff, rot_mk, mem_mk, jw_mk, Cond]
  simp only [toY hn0]
  constructor
  · intro h
    have h1 := h n (by omega)
    have h2 := h 0 (by omega)
    have h3 := h (n - 1) (by omega)
    refine ⟨?_, ?_, fun i hi hi1 hi2 => ?_, ?_⟩
    · split_ifs at h1 <;> first | omega | contradiction | exact h1
    · split_ifs at h2 <;> first | omega | contradiction | simpa using h2
    · have h4 := h i (by omega)
      split_ifs at h4 <;> first | omega | contradiction | simpa using h4
    · split_ifs at h3 <;> try (first | omega | contradiction)
      rw [show n - 1 + 1 - 1 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega] at h3
      exact h3.symm
  · rintro ⟨ha, hb, hC, hD⟩ i hi
    by_cases e1 : i = n
    · subst e1
      split_ifs <;> first | omega | contradiction | exact ha
    by_cases e2 : i = 0
    · subst e2
      split_ifs <;> first | omega | contradiction | simpa using hb
    by_cases e3 : i = n - 1
    · subst e3
      split_ifs <;> try (first | omega | contradiction)
      rw [show n - 1 + 1 - 1 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega]
      exact hD.symm
    · split_ifs <;> try (first | omega | contradiction)
      rw [show i + 1 - 1 = i by omega]
      exact hC i (by omega) (by omega) (by omega)

lemma lhs_eval {d n : ℕ} (hn : 2 ≤ n) (A : LocalMatrix d) (y z : Fin n → Fin d) :
    productInputContraction (r := 1) (m := n)
      (transposeRegisterSet {⟨n, by omega⟩} (permutation d (1 + n) (finRotate (1 + n))))
      ![A] y z = A (y ⟨0, by omega⟩) (y ⟨n - 1, by omega⟩) * if Cond hn y z then 1 else 0 := by
  simp only [productInputContraction, transposeRegisterSet, permutation,
    QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, comp_symm_iff, sum_fin1]
  simp only [key hn, Fin.prod_univ_one, Matrix.cons_val_zero]
  simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases hc : Cond hn y z <;> simp [hc]

theorem solution (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (A : LocalMatrix d) :
    productInputContraction (r := 1) (m := n)
      (transposeRegisterSet {⟨n, by omega⟩} (permutation d (1 + n) (finRotate (1 + n))))
      ![A] =
    orderedReshuffles n hn (leadingInput n (by omega) A) := by
  funext y z
  rw [lhs_eval hn, rhs_eval hn]
