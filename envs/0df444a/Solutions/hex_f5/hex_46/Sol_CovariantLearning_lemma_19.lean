-- Prove2me | solution 1 for CovariantLearning.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:10:56.748062+00:00
-- url     : https://prove2.me/submissions/e984ea74-c74c-493d-9a8d-424cff0d27d1

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder
open CovariantLearning

section Comb
variable {μ : Type} [Fintype μ] [DecidableEq μ]

lemma occOf_eq_card {t : ℕ} (w : Fin t → μ) (j : μ) :
    occOf w j = Fintype.card {a // w a = j} := by
  unfold occOf
  rw [Fintype.card_subtype]

lemma exists_perm_of_occ {t : ℕ} (w w' : Fin t → μ) (h : ∀ j, occOf w j = occOf w' j) :
    ∃ σ : Equiv.Perm (Fin t), w' ∘ σ = w := by
  have e : ∀ c, {a // w a = c} ≃ {b // w' b = c} := fun c =>
    Fintype.equivOfCardEq (by rw [← occOf_eq_card, ← occOf_eq_card, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun a => Equiv.ofFiberEquiv_map e a⟩

lemma occOf_comp_perm {t : ℕ} (w : Fin t → μ) (σ : Equiv.Perm (Fin t)) (j : μ) :
    occOf (w ∘ σ) j = occOf w j := by
  rw [occOf_eq_card, occOf_eq_card]
  exact Fintype.card_congr (σ.subtypeEquiv (fun a => Iff.rfl))

lemma exists_word {t : ℕ} (f : μ → ℕ) (hf : ∑ j, f j = t) :
    ∃ w : Fin t → μ, ∀ j, occOf w j = f j := by
  have e : Fin t ≃ Σ j, Fin (f j) := Fintype.equivOfCardEq (by simp [hf])
  refine ⟨fun r => (e r).1, fun j => ?_⟩
  rw [occOf_eq_card]
  have : {a // (e a).1 = j} ≃ Fin (f j) :=
    (e.subtypeEquiv (p := fun a => (e a).1 = j) (q := fun s => s.1 = j) (fun a => Iff.rfl)).trans
      (Equiv.sigmaSubtype j)
  rw [Fintype.card_congr this, Fintype.card_fin]

lemma card_words {t : ℕ} (f : μ → ℕ) (hf : ∑ j, f j = t) :
    (Finset.univ.filter (fun w : Fin t → μ => ∀ j, occOf w j = f j)).card * ∏ j, (f j).factorial
      = t.factorial := by
  obtain ⟨w0, hw0⟩ := exists_word (t := t) f hf
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin t))).card =
      ∑ w ∈ (Finset.univ : Finset (Fin t → μ)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => w0 ∘ σ = w)).card :=
    Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin t → μ => ∀ j, occOf w j = f j)]
  have h2 : ∀ w ∈ Finset.univ.filter (fun w : Fin t → μ => ¬ ∀ j, occOf w j = f j),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => w0 ∘ σ = w)).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply (Finset.mem_filter.mp hw).2
    intro j
    rw [← hσ, occOf_comp_perm, hw0]
  have h3 : ∀ w ∈ Finset.univ.filter (fun w : Fin t → μ => ∀ j, occOf w j = f j),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin t) => w0 ∘ σ = w)).card = ∏ j, (f j).factorial := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    obtain ⟨τ, hτ⟩ := exists_perm_of_occ w w0 (fun j => by rw [hw', hw0])
    have hs := DomMulAct.stabilizer_card w0
    rw [Fintype.card_subtype] at hs
    have : ∏ i, (Fintype.card {a // w0 a = i}).factorial = ∏ j, (f j).factorial :=
      Finset.prod_congr rfl fun j _ => by rw [← occOf_eq_card, hw0]
    rw [← this, ← hs]
    apply Finset.card_bij (fun σ _ => σ * τ⁻¹)
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext x
      have := congrFun hσ' (τ⁻¹ x)
      have h4 := congrFun hτ (τ⁻¹ x)
      simp only [Function.comp, Equiv.Perm.coe_mul] at *
      rw [this, ← h4]; simp
    · intro a _ b _ hab
      exact mul_right_cancel hab
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨b * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext x
      have := congrFun hb' (τ x)
      simp only [Function.comp, Equiv.Perm.coe_mul] at *
      rw [this, ← congrFun hτ x]; rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
  simp
end Comb

section Main
open Classical

lemma sqrt_prod_nonneg {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Real.sqrt_mul (hf a)]

lemma sqrt_two_inv_pow (t : ℕ) : (Real.sqrt 2)⁻¹ ^ t = Real.sqrt ((2:ℝ)⁻¹ ^ t) := by
  have h : ((2:ℝ)⁻¹) ^ t = ((Real.sqrt 2)⁻¹ ^ t) ^ 2 := by
    have h0 : (Real.sqrt 2)⁻¹ ^ 2 = (2:ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← pow_mul, mul_comm, pow_mul, h0]
  rw [h, Real.sqrt_sq (by positivity)]

lemma real_id (N M T Cp Nf : ℝ) (t : ℕ) (hNM : N * M = T) (hT : 0 < T) (hM : 0 < M) (hCp : 0 ≤ Cp)
    (hNf : Nf = Cp * M) :
    N * Real.sqrt (M / T) * (Real.sqrt 2)⁻¹ ^ t * Real.sqrt (Nf / T) =
      Real.sqrt ((2:ℝ)⁻¹ ^ t * Cp) := by
  have hMT : 0 ≤ M / T := by positivity
  have h1 : Real.sqrt (Nf / T) = Real.sqrt Cp * Real.sqrt (M / T) := by
    rw [hNf, mul_div_assoc, Real.sqrt_mul hCp]
  have h2 : Real.sqrt (M / T) * Real.sqrt (M / T) = M / T := Real.mul_self_sqrt hMT
  have h3 : N * (M / T) = 1 := by rw [← mul_div_assoc, hNM]; field_simp
  rw [Real.sqrt_mul (by positivity), ← sqrt_two_inv_pow, h1]
  calc N * Real.sqrt (M / T) * (Real.sqrt 2)⁻¹ ^ t * (Real.sqrt Cp * Real.sqrt (M / T))
      = (Real.sqrt 2)⁻¹ ^ t * Real.sqrt Cp * (N * (Real.sqrt (M / T) * Real.sqrt (M / T))) := by ring
    _ = _ := by rw [h2, h3, mul_one]

variable {t q : ℕ}

lemma VplusT_mulVec (v : (Fin t → Fin q) → ℂ) (w' : Fin t → Fin q × Fin 2) :
    (VplusT t q *ᵥ v) w' = ((Real.sqrt 2 : ℂ)⁻¹) ^ t * v (fun r => (w' r).1) := by
  simp only [Matrix.mulVec, dotProduct, VplusT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun r => (w' r).1)]
  · simp
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (funext fun r => (h r).symm)
  · simp

lemma occ_fst (w' : Fin t → Fin q × Fin 2) (i : Fin q) :
    occOf (fun r => (w' r).1) i = occOf w' (i, 0) + occOf w' (i, 1) := by
  unfold occOf
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases hw : w' r with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    fin_cases b <;> simp
  · rw [Finset.disjoint_filter]
    intro r _ h1 h2
    rw [h1] at h2
    simp at h2

lemma dicke_star {μ : Type} [Fintype μ] [DecidableEq μ] (n : Occ t μ) (w : Fin t → μ) :
    star (dicke n w) = if ∀ j, occOf w j = (n.1 j : ℕ) then
      ((Real.sqrt ((occFact n : ℝ) / t.factorial) : ℝ) : ℂ) else 0 := by
  unfold dicke
  split_ifs <;> simp

noncomputable def Ncl {μ : Type} [Fintype μ] [DecidableEq μ] (n : Occ t μ) : ℕ :=
  (Finset.univ.filter (fun w : Fin t → μ => ∀ j, occOf w j = (n.1 j : ℕ))).card

/-- sum against a Dicke state of a class function -/
lemma dicke_sum {μ : Type} [Fintype μ] [DecidableEq μ] (n : Occ t μ) (F : (Fin t → μ) → ℂ) (K : ℂ)
    (hF : ∀ w, (∀ j, occOf w j = (n.1 j : ℕ)) → F w = K) :
    ∑ w, star (dicke n w) * F w =
      (Ncl n : ℂ) *
        ((Real.sqrt ((occFact n : ℝ) / t.factorial) : ℝ) : ℂ) * K := by
  have : ∀ w, star (dicke n w) * F w = if ∀ j, occOf w j = (n.1 j : ℕ) then
      ((Real.sqrt ((occFact n : ℝ) / t.factorial) : ℝ) : ℂ) * K else 0 := by
    intro w
    rw [dicke_star]
    split_ifs with h
    · rw [hF w h]
    · simp
  unfold Ncl
  rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    add_zero, nsmul_eq_mul, mul_assoc]

lemma card_occ {μ : Type} [Fintype μ] [DecidableEq μ] (n : Occ t μ) :
    (Ncl n : ℝ) *
      (occFact n : ℝ) = (t.factorial : ℝ) := by
  have := card_words (t := t) (fun j => (n.1 j : ℕ)) n.2
  unfold occFact Ncl
  exact_mod_cast this

lemma L_formula (v : (Fin t → Fin q) → ℂ)
    (hv : ∀ w w' : Fin t → Fin q, (∀ j, occOf w j = occOf w' j) → v w = v w')
    (m : Occ t (Fin q × Fin 2)) (w1 : Fin t → Fin q)
    (hw1 : ∀ i, occOf w1 i = (m.1 (i, 0) : ℕ) + m.1 (i, 1)) :
    ((Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ v) m =
      (Ncl m : ℂ) *
        ((Real.sqrt ((occFact m : ℝ) / t.factorial) : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℂ)⁻¹) ^ t * v w1) := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Bocc, Matrix.of_apply]
  apply dicke_sum
  intro w hw
  have := VplusT_mulVec v w
  simp only [Matrix.mulVec, dotProduct] at this
  rw [this]
  congr 1
  apply hv
  intro j
  rw [occ_fst, hw, hw, hw1]

lemma occFact_pair (m : Occ t (Fin q × Fin 2)) :
    occFact m = ∏ i : Fin q, ((m.1 (i, 0) : ℕ).factorial * (m.1 (i, 1) : ℕ).factorial) := by
  unfold occFact
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

lemma sum_pair (m : Occ t (Fin q × Fin 2)) :
    ∑ i : Fin q, ((m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ)) = t := by
  have := m.2
  rw [Fintype.sum_prod_type] at this
  simpa [Fin.sum_univ_two] using this

lemma fact_rel (m : Occ t (Fin q × Fin 2)) (n : Occ t (Fin q))
    (h : ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i) :
    (occFact n : ℝ) = (∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) * (occFact m : ℝ) := by
  rw [occFact_pair]
  unfold occFact
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := (n.1 i : ℕ)) (k := (m.1 (i, 0) : ℕ))
    (by rw [← h i]; exact Nat.le_add_right _ _)
  have h2 : (n.1 i : ℕ) - (m.1 (i, 0) : ℕ) = (m.1 (i, 1) : ℕ) := by rw [← h i]; simp
  rw [h2] at h1
  rw [← h1]; push_cast; ring

lemma occFact_pos {μ : Type} [Fintype μ] [DecidableEq μ] (n : Occ t μ) : 0 < (occFact n : ℝ) := by
  unfold occFact
  exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos _

lemma dicke_class (n : Occ t (Fin q)) (w w' : Fin t → Fin q)
    (hww : ∀ j, occOf w j = occOf w' j) : dicke n w = dicke n w' := by
  unfold dicke
  by_cases h : ∀ j, occOf w' j = (n.1 j : ℕ)
  · rw [if_pos h, if_pos (fun j => by rw [hww, h])]
  · rw [if_neg h, if_neg (fun h' => h (fun j => by rw [← hww, h']))]

theorem part2 (n : Occ t (Fin q)) :
    (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ dicke n = fun m : Occ t (Fin q × Fin 2) =>
        if ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i then
          (Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) : ℂ)
        else 0 := by
  funext m
  obtain ⟨w1, hw1⟩ := exists_word (t := t) (fun i : Fin q => (m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ))
    (sum_pair m)
  rw [L_formula (dicke n) ?_ m w1 hw1]
  · have hd : dicke n w1 = if ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i then
        ((Real.sqrt ((occFact n : ℝ) / t.factorial) : ℝ) : ℂ) else 0 := by
      unfold dicke
      simp only [hw1]
    rw [hd]
    split_ifs with h
    · have hr := real_id _ _ _ (∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) (occFact n : ℝ) t
        (card_occ m) (by positivity) (occFact_pos m)
        (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (fact_rel m n h)
      rw [← hr]
      push_cast
      ring
    · simp
  · exact dicke_class n

lemma sym_class (v : (Fin t → Fin q) → ℂ) (hv : v ∈ symSubspace t (Fin q))
    (w w' : Fin t → Fin q) (hww : ∀ j, occOf w j = occOf w' j) : v w = v w' := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_occ w w' hww
  have hv' : ∀ σ : Equiv.Perm (Fin t), (permOp t (Fin q) σ) *ᵥ v = v := hv
  have h := congrFun (hv' σ) w'
  simp only [Matrix.mulVec, dotProduct, permOp, Matrix.of_apply] at h
  rw [Finset.sum_eq_single (w' ∘ σ)] at h
  · rw [if_pos (by funext x; simp), one_mul, hσ] at h
    exact h
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h'
    apply hb
    rw [h']
    funext x; simp
  · simp

lemma bs_aux (C a p : ℝ) (hC : 0 < C) (ha : 0 < a) (hp : 0 < p) :
    C * Real.sqrt a / Real.sqrt (p * (C * a)) = Real.sqrt (C * p⁻¹) := by
  rw [Real.sqrt_mul hp.le, Real.sqrt_mul hC.le, Real.sqrt_mul hC.le, Real.sqrt_inv]
  have h1 := Real.mul_self_sqrt hC.le
  have h2 := Real.sqrt_pos.mpr hC
  have h3 := Real.sqrt_pos.mpr ha
  have h4 := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [h1]

lemma bsAmp_zero (n m1 m2 : ℕ) (h : m1 + m2 = n) :
    bsAmp n 0 m1 m2 = Real.sqrt ((n.choose m1 : ℝ) * (2:ℝ)⁻¹ ^ n) := by
  unfold bsAmp
  rw [if_pos (by omega)]
  have hm1 : m1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hsum : (∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (0 + 1),
      if j + l = m1 then (n.choose j : ℝ) * ((Nat.choose 0 l : ℕ) : ℝ) * (-1) ^ (0 - l) else 0)
      = (n.choose m1 : ℝ) := by
    simp only [zero_add, Finset.sum_range_one, add_zero, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.sub_self, pow_zero]
    rw [Finset.sum_ite_eq' _ m1, if_pos hm1]
  rw [hsum]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := m1) (by omega)
  have h2 : n - m1 = m2 := by omega
  rw [h2] at h1
  have h3 : (n.factorial : ℝ) = (n.choose m1 : ℝ) * ((m1.factorial : ℝ) * m2.factorial) := by
    rw [← h1]; push_cast; ring
  rw [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, h3, inv_pow]
  exact bs_aux _ _ _ (by exact_mod_cast Nat.choose_pos (by omega)) (by positivity) (by positivity)

theorem part1 (v : (Fin t → Fin q) → ℂ) (hv : v ∈ symSubspace t (Fin q)) :
    (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ v =
        (UBSq t q * Vvac t q * Bocc t (Fin q)) *ᵥ v := by
  funext m
  have hsum := sum_pair m
  have hle : ∀ i : Fin q, (m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ) < t + 1 := by
    intro i
    have := Finset.single_le_sum (f := fun i : Fin q => (m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let nm : Occ t (Fin q) := ⟨fun i => ⟨(m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ), hle i⟩, hsum⟩
  have hnm : ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = nm.1 i := fun i => rfl
  let ex : Occ t (Fin q × Fin 2) := ⟨fun p => if p.2 = 0 then nm.1 p.1 else 0, by
    rw [Fintype.sum_prod_type]
    simpa [Fin.sum_univ_two] using hsum⟩
  have hex0 : ∀ i, (ex.1 (i, 0) : ℕ) = nm.1 i := fun i => rfl
  have hex1 : ∀ i, (ex.1 (i, 1) : ℕ) = 0 := fun i => rfl
  obtain ⟨w1, hw1⟩ := exists_word (t := t) (fun i : Fin q => (m.1 (i, 0) : ℕ) + (m.1 (i, 1) : ℕ)) hsum
  rw [L_formula v (sym_class v hv) m w1 hw1]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hg : (Bocc t (Fin q) *ᵥ v) nm =
      (Ncl nm : ℂ) *
        ((Real.sqrt ((occFact nm : ℝ) / t.factorial) : ℝ) : ℂ) * v w1 := by
    simp only [Matrix.mulVec, dotProduct, Bocc, Matrix.of_apply]
    apply dicke_sum
    intro w hw
    exact sym_class v hv w w1 (fun j => by rw [hw, hw1])
  have hV : (Vvac t q *ᵥ (Bocc t (Fin q) *ᵥ v)) ex = (Bocc t (Fin q) *ᵥ v) nm := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single nm]
    · simp only [Vvac, Matrix.of_apply]
      rw [if_pos (fun i => ⟨hex0 i, hex1 i⟩), one_mul]
    · intro n _ hn
      simp only [Vvac, Matrix.of_apply]
      rw [if_neg, zero_mul]
      intro h
      apply hn
      apply Subtype.ext
      funext i
      apply Fin.ext
      rw [← (h i).1, hex0]
    · simp
  have hU : UBSq t q m ex =
      ((Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((nm.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) : ℝ) : ℂ) := by
    simp only [UBSq, Matrix.of_apply]
    rw [← Complex.ofReal_prod]
    congr 1
    have : ∀ i : Fin q, bsAmp (ex.1 (i, 0)) (ex.1 (i, 1)) (m.1 (i, 0)) (m.1 (i, 1)) =
        Real.sqrt (((nm.1 i : ℕ).choose (m.1 (i, 0)) : ℝ) * (2:ℝ)⁻¹ ^ (nm.1 i : ℕ)) := by
      intro i
      rw [hex0, hex1]
      exact bsAmp_zero _ _ _ (hnm i)
    rw [Finset.prod_congr rfl (fun i _ => this i), sqrt_prod_nonneg _ _ (fun i => by positivity),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, nm.2, mul_comm]
  have hmain : (UBSq t q *ᵥ (Vvac t q *ᵥ (Bocc t (Fin q) *ᵥ v))) m =
      UBSq t q m ex * (Vvac t q *ᵥ (Bocc t (Fin q) *ᵥ v)) ex := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_single ex
    · intro n' _ hn'
      by_cases hc : ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = (n'.1 (i, 0) : ℕ) + n'.1 (i, 1)
      · have : (Vvac t q *ᵥ (Bocc t (Fin q) *ᵥ v)) n' = 0 := by
          rw [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero
          intro n _
          simp only [Vvac, Matrix.of_apply]
          rw [if_neg, zero_mul]
          intro h
          apply hn'
          apply Subtype.ext
          funext p
          obtain ⟨i, b⟩ := p
          apply Fin.ext
          have h1 := (h i).2
          have h2 := hc i
          fin_cases b
          · show (n'.1 (i, 0) : ℕ) = (ex.1 (i, 0) : ℕ)
            rw [hex0, ← hnm]; omega
          · show (n'.1 (i, 1) : ℕ) = (ex.1 (i, 1) : ℕ)
            rw [hex1]; exact h1
        rw [this, mul_zero]
      · push Not at hc
        obtain ⟨i, hi⟩ := hc
        have : UBSq t q m n' = 0 := by
          simp only [UBSq, Matrix.of_apply]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          unfold bsAmp
          rw [if_neg hi]; simp
        rw [this, zero_mul]
    · simp
  rw [hmain, hU, hV, hg]
  -- final algebra
  have hr := real_id _ _ _ (∏ i, ((nm.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) (occFact nm : ℝ) t
    (card_occ m) (by positivity) (occFact_pos m)
    (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (fact_rel m nm hnm)
  have h1 : (Ncl nm : ℝ) *
      (Real.sqrt ((occFact nm : ℝ) / t.factorial) * Real.sqrt ((occFact nm : ℝ) / t.factorial)) = 1 := by
    rw [Real.mul_self_sqrt (by positivity), ← mul_div_assoc, card_occ nm]
    have : (0:ℝ) < t.factorial := by positivity
    field_simp
  set Nm : ℝ := (Ncl m : ℝ) with hNm
  set Nn : ℝ := (Ncl nm : ℝ) with hNn
  set s : ℝ := Real.sqrt ((occFact nm : ℝ) / t.factorial) with hs
  set R : ℝ := Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((nm.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) with hR
  set a : ℝ := Real.sqrt ((occFact m : ℝ) / t.factorial) with ha
  have key : Nm * a * (Real.sqrt 2)⁻¹ ^ t = R * (Nn * s) := by
    linear_combination (Nn * s) * hr + (-(Nm * a * (Real.sqrt 2)⁻¹ ^ t)) * h1
  have keyC := congrArg (fun x : ℝ => (x : ℂ)) key
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at keyC
  have e1 : (Ncl m : ℂ) = (Nm : ℂ) := by
    rw [hNm]; push_cast; rfl
  have e2 : (Ncl nm : ℂ) = (Nn : ℂ) := by
    rw [hNn]; push_cast; rfl
  rw [e1, e2]
  linear_combination (v w1) * keyC

end Main

theorem solution (t q : ℕ) :
    (∀ v ∈ symSubspace t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ v =
        (UBSq t q * Vvac t q * Bocc t (Fin q)) *ᵥ v) ∧
    (∀ n : Occ t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ dicke n = fun m : Occ t (Fin q × Fin 2) =>
        if ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i then
          (Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) : ℂ)
        else 0) :=
  ⟨fun v hv => part1 v hv, fun n => part2 n⟩
