-- Prove2me | solution 1 for ShadowIncapacity.proposition_S19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:22:11.71977+00:00
-- url     : https://prove2.me/submissions/79877a3e-4cf9-401c-9d92-660e98dc93ca

import Mathlib
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation
import Theorems.hex_75.hex_02.Thm_ShadowIncapacity_proposition_S18

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

namespace S19aux

/-- The entries of `C(E_{ab})`, from Proposition S18. -/
noncomputable def cval (a b p q : Fin 2) : ℂ :=
  (if p = a ∧ q = b then (if a = 0 ∧ b = 0 then 1 else 1 / 4) else 0) +
    (if a = 1 ∧ b = 1 ∧ p = 0 ∧ q = 0 then 3 / 4 else 0)

lemma Cq_single (a b p q : Fin 2) : Cq (Matrix.single a b 1) p q = cval a b p q := by
  obtain ⟨h00, h11, h01, h10⟩ := proposition_S18
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [h00]; fin_cases p <;> fin_cases q <;> simp [cval, Matrix.single_apply]
  · rw [h01]; fin_cases p <;> fin_cases q <;> simp [cval, Matrix.single_apply]
  · rw [h10]; fin_cases p <;> fin_cases q <;> simp [cval, Matrix.single_apply]
  · rw [h11]; fin_cases p <;> fin_cases q <;> simp [cval, Matrix.single_apply]


lemma excit_apply (d : ℕ) (j i : Fin d) : excit d j i = if i = j then 1 else 0 := rfl

/-- If `y` vanishes off `j`, then `y = e_j ↔ y_j = 1`. -/
lemma eq_excit_iff {d : ℕ} (j : Fin d) (y : Fin d → Fin 2) (h : ∀ i, i ≠ j → y i = 0) :
    y = excit d j ↔ y j = 1 := by
  constructor
  · rintro rfl; simp [excit]
  · intro hj; funext i
    by_cases hi : i = j
    · subst hi; simp [excit, hj]
    · simp [excit, hi, h i hi]

lemma eq_zero_iff {d : ℕ} (j : Fin d) (y : Fin d → Fin 2) (h : ∀ i, i ≠ j → y i = 0) :
    y = (fun _ => 0) ↔ y j = 0 := by
  constructor
  · rintro rfl; rfl
  · intro hj; funext i
    by_cases hi : i = j
    · subst hi; exact hj
    · exact h i hi

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- The product formula behind (S118). -/
lemma core {d : ℕ} (j k : Fin d) (y y' : Fin d → Fin 2) :
    ∏ i, cval (excit d j i) (excit d k i) (y i) (y' i) =
      (if y = excit d j ∧ y' = excit d k then (if j = k then 1 / 4 else 1 / 16) else 0) +
        (if j = k ∧ y = (fun _ => 0) ∧ y' = (fun _ => 0) then 3 / 4 else 0) := by
  by_cases hjk : j = k
  · subst hjk
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∀ i ∈ Finset.univ.erase j, cval (excit d j i) (excit d j i) (y i) (y' i) =
        if y i = 0 ∧ y' i = 0 then 1 else 0 := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [cval, excit, hij]
    rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
    by_cases hall : ∀ i ∈ Finset.univ.erase j, y i = 0 ∧ y' i = 0
    · have hy : ∀ i, i ≠ j → y i = 0 := fun i hi =>
        (hall i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)).1
      have hy' : ∀ i, i ≠ j → y' i = 0 := fun i hi =>
        (hall i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)).2
      rw [if_pos hall]
      simp only [eq_excit_iff j y hy, eq_excit_iff j y' hy', eq_zero_iff j y hy,
        eq_zero_iff j y' hy']
      simp only [excit_apply, if_true, cval]
      rcases fin2_cases (y j) with h1 | h1 <;> rcases fin2_cases (y' j) with h2 | h2 <;>
        simp [h1, h2]
    · rw [if_neg hall]
      have h1 : ¬ (y = excit d j ∧ y' = excit d j) := by
        rintro ⟨rfl, rfl⟩
        apply hall
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [excit, hij]
      have h2 : ¬ (j = j ∧ y = (fun _ => 0) ∧ y' = (fun _ => 0)) := by
        rintro ⟨-, rfl, rfl⟩
        exact hall fun i _ => ⟨rfl, rfl⟩
      rw [if_neg h1, if_neg h2]; ring
  · have hf : ∀ i, cval (excit d j i) (excit d k i) (y i) (y' i) =
        if y i = excit d j i ∧ y' i = excit d k i then
          (if i = j ∨ i = k then (1 / 4 : ℂ) else 1) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hik : i ≠ k := hjk
        simp [cval, excit, hik]
      · by_cases hik : i = k
        · subst hik; simp [cval, excit, hij]
        · simp [cval, excit, hij, hik]
    simp only [hf]
    rw [Finset.prod_ite_zero]
    have hw : ∏ i, (if i = j ∨ i = k then (1 / 4 : ℂ) else 1) = 1 / 16 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have : (Finset.univ.filter fun i => i = j ∨ i = k) = {j, k} := by
        ext i; simp
      rw [this, Finset.card_pair hjk]; norm_num
    rw [hw]
    have hiff : (∀ i, y i = excit d j i ∧ y' i = excit d k i) ↔
        (y = excit d j ∧ y' = excit d k) := by
      constructor
      · intro h; exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
      · rintro ⟨rfl, rfl⟩ i; exact ⟨rfl, rfl⟩
    simp only [Finset.mem_univ, true_implies, hiff, hjk, if_false, false_and, add_zero]


/-- Collapsing the sums against the encoding isometry. -/
lemma collapse {d : ℕ} (r : Fin d → Fin d → ℂ) (G : (Fin d → Fin 2) → (Fin d → Fin 2) → ℂ) :
    ∑ x, ∑ x', (∑ j, ∑ k, (if x = excit d j then (1 : ℂ) else 0) * r j k *
        (if x' = excit d k then (1 : ℂ) else 0)) * G x x' =
      ∑ j, ∑ k, r j k * G (excit d j) (excit d k) := by
  simp only [Finset.sum_mul]
  calc ∑ x, ∑ x', ∑ j, ∑ k, (if x = excit d j then (1 : ℂ) else 0) * r j k *
          (if x' = excit d k then (1 : ℂ) else 0) * G x x'
      = ∑ x, ∑ j, ∑ x', ∑ k, (if x = excit d j then (1 : ℂ) else 0) * r j k *
          (if x' = excit d k then (1 : ℂ) else 0) * G x x' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ x', ∑ k, (if x = excit d j then (1 : ℂ) else 0) * r j k *
          (if x' = excit d k then (1 : ℂ) else 0) * G x x' := Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ k, ∑ x', (if x = excit d j then (1 : ℂ) else 0) * r j k *
          (if x' = excit d k then (1 : ℂ) else 0) * G x x' :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ x, ∑ x', (if x = excit d j then (1 : ℂ) else 0) * r j k *
          (if x' = excit d k then (1 : ℂ) else 0) * G x x' :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ k, r j k * G (excit d j) (excit d k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp [ite_mul, mul_ite, Finset.sum_ite_eq']

lemma lhs_entry {d : ℕ} (ρ : Op (Fin d)) (y y' : Fin d → Fin 2) :
    tensorPow Cq d (Wd d * ρ * (Wd d)ᴴ) y y' =
      ∑ j, ∑ k, ρ j k * ∏ i, cval (excit d j i) (excit d k i) (y i) (y' i) := by
  have hX : ∀ x x', (Wd d * ρ * (Wd d)ᴴ) x x' = ∑ j, ∑ k,
      (if x = excit d j then (1 : ℂ) else 0) * ρ j k * (if x' = excit d k then (1 : ℂ) else 0) := by
    intro x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wd, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp only [tensorPow, Matrix.of_apply, hX, Cq_single]
  exact collapse ρ (fun x x' => ∏ i, cval (x i) (x' i) (y i) (y' i))

lemma star_ite_one_zero (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

lemma rhs_entry {d : ℕ} (ρ : Op (Fin d)) (y y' : Fin d → Fin 2) :
    (flagEmb d * dephErasure d (1 / 4) (1 / 4) ρ * (flagEmb d)ᴴ) y y' =
      (if y = (fun _ => 0) ∧ y' = (fun _ => 0) then (3 / 4 : ℂ) * ρ.trace else 0) +
        ∑ j, ∑ k, (if y = excit d j ∧ y' = excit d k then
          (if j = k then (1 / 4 : ℂ) else 1 / 16) * ρ j k else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option, flagEmb,
    Matrix.of_apply, dephErasure, Option.elim, Wd, star_ite_one_zero]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · by_cases hy : y = (fun _ => 0) <;> by_cases hy' : y' = (fun _ => 0) <;>
      simp [hy, hy'] <;> norm_num
  · simp only [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hy : y = excit d j <;> by_cases hy' : y' = excit d k <;> simp only [hy, hy',
      if_true, if_false, and_self, and_true, and_false, false_and, mul_one, mul_zero, zero_mul,
      one_mul]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]; ring

end S19aux

open S19aux in
/-- **Proposition S19** (Exact dephased-erasure channel; arXiv:2607.24693v3, p. S22). For every
`d ≥ 1` and every state `ρ` on `C^d`, the output of `C^{⊗d}` on the encoded state `W_d ρ W_d†` lies in
`span{|e₁⟩, …, |e_d⟩} ⊕ span{|vac⟩}` (S117), and after identifying `|j⟩ ↔ |e_j⟩` and the erasure flag
`|e⟩ ↔ |vac⟩` it equals `T^{(d)}_{q,η}(ρ) = q Z_η(ρ) ⊕ (1 − q) Tr(ρ)|e⟩⟨e|` (S118) with
`q = η = 1/4`, `Z_η = η id + (1 − η)Δ` (S119). -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (ρ : Op (Fin d)) (hρ : IsDensity ρ) :
    tensorPow Cq d (Wd d * ρ * (Wd d)ᴴ) =
      flagEmb d * dephErasure d (1 / 4) (1 / 4) ρ * (flagEmb d)ᴴ := by
  ext y y'
  rw [lhs_entry, rhs_entry]
  simp only [core, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · by_cases h : y = (fun _ => 0) ∧ y' = (fun _ => 0)
    · have h' : ∀ j k : Fin d, (j = k ∧ y = (fun _ => 0) ∧ y' = (fun _ => 0)) ↔ j = k :=
        fun j k => ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩
      simp only [h', if_pos h, Matrix.trace, Matrix.diag, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · have h' : ∀ j k : Fin d, ¬ (j = k ∧ y = (fun _ => 0) ∧ y' = (fun _ => 0)) :=
        fun j k hh => h hh.2
      simp [h', h]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
