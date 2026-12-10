-- Prove2me | solution 1 for OptBins.max_load
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T21:59:59.654472+00:00
-- url     : https://prove2.me/submissions/bc688b61-5f9f-4a28-a230-8bda5f89393b

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBinsSol

open Finset OptBins

lemma load_eq_sum {n B : ℕ} (f : Fin n → Fin B) (j : Fin B) :
    load f j = ∑ i, if f i = j then 1 else 0 := by
  unfold load; rw [Finset.card_filter]

lemma load_cons {n B : ℕ} (a : Fin B) (g : Fin n → Fin B) (j : Fin B) :
    load (Fin.cons a g : Fin (n + 1) → Fin B) j = load g j + if a = j then 1 else 0 := by
  rw [load_eq_sum, load_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_load {n B : ℕ} (f : Fin n → Fin B) : ∑ j, load f j = n := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))]
  simp

/-- the number of throws with load vector `L` -/
noncomputable def cnt (n B : ℕ) (L : Fin B → ℕ) : ℕ :=
  (univ.filter fun f : Fin n → Fin B => load f = L).card

lemma cnt_succ (n B : ℕ) (L : Fin B → ℕ) :
    cnt (n + 1) B L = ∑ a : Fin B, if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0 := by
  unfold cnt
  rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (load (Fin.consEquiv (fun _ : Fin (n+1) => Fin B) (a, g)) = L) ↔
        load g = L - Pi.single a 1 := by
      change load (Fin.cons a g : Fin (n+1) → Fin B) = L ↔ _
      constructor
      · intro h; funext j
        have hj' := congrFun h j
        rw [load_cons] at hj'
        by_cases hj : a = j
        · subst hj; simp at hj' ⊢; omega
        · simp [hj, Pi.single_apply, Ne.symm hj] at hj' ⊢; omega
      · intro h; funext j; rw [load_cons, h]
        by_cases hj : a = j
        · subst hj; simp; omega
        · simp [hj, Pi.single_apply, Ne.symm hj]
    simp only [this]
  · apply Finset.sum_eq_zero
    intro g _
    rw [if_neg]
    intro h
    have := congrFun h a
    change load (Fin.cons a g : Fin (n+1) → Fin B) a = L a at this
    rw [load_cons, if_pos rfl] at this
    exact ha (by rw [← this]; exact Nat.le_add_left 1 _)

lemma cnt_mul (n B : ℕ) : ∀ L : Fin B → ℕ, ∑ j, L j = n →
    cnt n B L * ∏ j, (L j).factorial = n.factorial := by
  induction n with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      funext j; exact (Finset.sum_eq_zero_iff.mp hL) j (mem_univ _)
    subst hL0
    unfold cnt
    simp only [Pi.zero_apply, Nat.factorial_zero, prod_const_one, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; funext j; simp [load]
  | succ n ih =>
    intro L hL
    rw [cnt_succ, Finset.sum_mul]
    have key : ∀ a : Fin B, (if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0) *
        ∏ j, (L j).factorial = n.factorial * L a := by
      intro a
      split_ifs with ha
      · obtain ⟨L', hL'⟩ : ∃ L' : Fin B → ℕ, L' = L - Pi.single a 1 := ⟨_, rfl⟩
        rw [← hL']
        have hLj : ∀ j, L' j = L j - if j = a then 1 else 0 := by
          intro j; rw [hL']; by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        have hprod : ∏ j, (L j).factorial = L a * ∏ j, (L' j).factorial := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a),
            ← Finset.mul_prod_erase univ (fun j => (L' j).factorial) (mem_univ a)]
          have h1 : ∏ x ∈ univ.erase a, (L x).factorial =
              ∏ x ∈ univ.erase a, (L' x).factorial := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have : x ≠ a := Finset.ne_of_mem_erase hx
            rw [hLj x, if_neg this, Nat.sub_zero]
          rw [h1, hLj a, if_pos rfl, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
        have hsum : ∑ j, L' j = n := by
          have e : ∀ j, L j = L' j + if j = a then 1 else 0 := by
            intro j; rw [hLj j]; by_cases hj : j = a
            · subst hj; simp; omega
            · simp [hj]
          have : ∑ j, L j = ∑ j, L' j + 1 := by
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
            simp
          omega
        rw [hprod, mul_left_comm, ih _ hsum, mul_comm]
      · simp; omega
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, hL, Nat.factorial_succ]
    ring

open OblivCircuit in
theorem load_mult_real (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n := by
  classical
  unfold uprob
  have h := cnt_mul n B L hL
  unfold cnt at h
  have hp : (0 : ℝ) < ∏ j, ((L j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_left_inj' (by positivity), eq_div_iff hp.ne']
  have h' : ((Finset.univ.filter fun f : Fin n → Fin B => load f = L).card : ℝ) *
      ∏ j, ((L j).factorial : ℝ) = n.factorial := by exact_mod_cast h
  convert h' using 3
  congr 1
  ext f
  simp

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    uprob E = uprob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma uprob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    uprob E = 0 := by
  classical
  unfold uprob
  rw [Finset.filter_false_of_mem (fun ω _ => h ω)]
  simp

lemma inner_sum {m : ℕ} (b : Fin (m + m)) :
    (∑ j : Fin m, if b = Fin.castAdd m j then 1 else 0) = if (b : ℕ) < m then 1 else 0 := by
  refine Fin.addCases (fun j0 => ?_) (fun j0 => ?_) b
  · have : ∀ j : Fin m, (Fin.castAdd m j0 = Fin.castAdd m j) ↔ (j0 = j) := fun j =>
      (Fin.castAdd_injective m m).eq_iff
    simp only [this, Finset.sum_ite_eq, mem_univ, if_true, Fin.val_castAdd, j0.isLt]
  · have : ∀ j : Fin m, Fin.natAdd m j0 ≠ Fin.castAdd m j := by
      intro j h; have := congrArg Fin.val h; simp at this; omega
    simp only [this, if_false, Finset.sum_const_zero, Fin.val_natAdd]
    rw [if_neg]; omega

lemma lowCount_eq_sum {n m : ℕ} (f : Fin n → Fin (m + m)) :
    lowCount f = ∑ j, lowLoads f j := by
  unfold lowCount lowLoads
  simp only [load_eq_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (inner_sum (f i)).symm

lemma sum_low_high {n m : ℕ} (f : Fin n → Fin (m + m)) :
    ∑ j, lowLoads f j + ∑ j, highLoads f j = n := by
  have := sum_load f
  rw [Fin.sum_univ_add] at this
  exact this

lemma load_eq_append_iff {n m : ℕ} (f : Fin n → Fin (m + m)) (L₁ L₂ : Fin m → ℕ) :
    load f = Fin.append L₁ L₂ ↔ lowLoads f = L₁ ∧ highLoads f = L₂ := by
  constructor
  · intro h
    constructor <;> funext j
    · simp only [lowLoads, h, Fin.append_left]
    · simp only [highLoads, h, Fin.append_right]
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact congrFun h1 j
    · rw [Fin.append_right]; exact congrFun h2 j

theorem bin_split_real (n m x : ℕ) (hm : 0 < m) (hx : x ≤ n) (L₁ L₂ : Fin m → ℕ) :
    uprob (fun f : Fin n → Fin (m + m) =>
        lowCount f = x ∧ lowLoads f = L₁ ∧ highLoads f = L₂)
      = ((n.choose x : ℝ) / 2 ^ n)
        * uprob (fun g : Fin x → Fin m => load g = L₁)
        * uprob (fun h : Fin (n - x) → Fin m => load h = L₂) := by
  by_cases h1 : ∑ j, L₁ j = x
  · by_cases h2 : ∑ j, L₂ j = n - x
    · rw [uprob_congr (F := fun f : Fin n → Fin (m + m) => load f = Fin.append L₁ L₂)]
      swap
      · intro f
        rw [load_eq_append_iff]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; rw [lowCount_eq_sum, h.1, h1]
      have hs : ∑ j, Fin.append L₁ L₂ j = n := by
        rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; omega
      rw [load_mult_real n (m + m) (by omega) _ hs, load_mult_real x m hm L₁ h1,
        load_mult_real (n - x) m hm L₂ h2]
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hc : (n.choose x : ℝ) * x.factorial * (n - x).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
      have hp1 : (0 : ℝ) < ∏ j, ((L₁ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hp2 : (0 : ℝ) < ∏ j, ((L₂ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have hpow : (m : ℝ) ^ n = (m : ℝ) ^ x * (m : ℝ) ^ (n - x) := by
        rw [← pow_add, Nat.add_sub_cancel' hx]
      rw [← hc]
      push_cast
      rw [show ((m : ℝ) + m) = 2 * m by ring, mul_pow, hpow]
      field_simp
    · have hz : uprob (fun h : Fin (n - x) → Fin m => load h = L₂) = 0 :=
        uprob_eq_zero fun h hh => h2 (by rw [← hh, sum_load])
      rw [hz, mul_zero]
      apply uprob_eq_zero
      rintro f ⟨hc, hl, hh⟩
      apply h2
      have := sum_low_high f
      rw [← lowCount_eq_sum, hc, hh] at this
      omega
  · have hz : uprob (fun g : Fin x → Fin m => load g = L₁) = 0 :=
      uprob_eq_zero fun g hg => h1 (by rw [← hg, sum_load])
    rw [hz, mul_zero, zero_mul]
    apply uprob_eq_zero
    rintro f ⟨hc, hl, -⟩
    apply h1
    rw [← hl, ← lowCount_eq_sum, hc]

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω

lemma uprob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : uprob E ≤ 1 := by
  classical
  unfold uprob
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_univ _

lemma uprob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ uprob E := by
  classical
  unfold uprob; positivity

lemma mgf_sum {n B : ℕ} (j : Fin B) (t : ℝ) :
    ∑ f : Fin n → Fin B, Real.exp (t * load f j) = ((B : ℝ) + (Real.exp t - 1)) ^ n := by
  classical
  have h1 : ∀ f : Fin n → Fin B, Real.exp (t * load f j) =
      ∏ i, Real.exp (if f i = j then t else 0) := by
    intro f
    rw [← Real.exp_sum, load_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin B) => Real.exp (if b = j then t else 0))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : ∀ b : Fin B, Real.exp (if b = j then t else 0) =
      1 + if b = j then Real.exp t - 1 else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma tail_generic {n B : ℕ} (hB : 0 < B) (j : Fin B) (s a : ℝ) :
    uprob (fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
      ≤ Real.exp (-(s * a)) * Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
  classical
  unfold uprob
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set S := (univ.filter fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
  have hcard : (S.card : ℝ) * Real.exp (s * a) ≤ ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [← mgf_sum j s]
    calc (S.card : ℝ) * Real.exp (s * a) = ∑ f ∈ S, Real.exp (s * a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, Real.exp (s * load f j) := by
          refine Finset.sum_le_sum fun f hf => ?_
          simp only [S, mem_filter, mem_univ, true_and] at hf
          exact Real.exp_le_exp.2 hf
      _ ≤ ∑ f, Real.exp (s * load f j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have hpos : (0 : ℝ) < (B : ℝ) + (Real.exp s - 1) := by
    have := Real.exp_pos s
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hy : (1 : ℝ) + (Real.exp s - 1) / B ≤ Real.exp ((Real.exp s - 1) / B) := by
    have := Real.add_one_le_exp ((Real.exp s - 1) / B); linarith
  have hy0 : (0 : ℝ) ≤ 1 + (Real.exp s - 1) / B := by
    rw [show (1 : ℝ) + (Real.exp s - 1) / B = ((B : ℝ) + (Real.exp s - 1)) / B by
      field_simp]
    positivity
  have hpow : ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n
      ≤ Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
    rw [← div_pow, show ((B : ℝ) + (Real.exp s - 1)) / B = 1 + (Real.exp s - 1) / B by
      field_simp]
    calc (1 + (Real.exp s - 1) / B) ^ n ≤ (Real.exp ((Real.exp s - 1) / B)) ^ n :=
          pow_le_pow_left₀ hy0 hy n
      _ = Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hea := Real.exp_pos (s * a)
  push_cast
  have hS : (S.card : ℝ) ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hea]; exact hcard
  calc (S.card : ℝ) / (B : ℝ) ^ n
      ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n :=
        div_le_div_of_nonneg_right hS (by positivity)
    _ = Real.exp (-(s * a)) * (((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

theorem chernoff_upper {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (1 + δ) * ((n : ℝ) / B) ≤ (load f j : ℝ))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set L := Real.log (1 + δ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have heL : Real.exp L = 1 + δ := Real.exp_log (by linarith)
  refine (uprob_mono (F := fun f : Fin n → Fin B => L * ((1 + δ) * μ) ≤ L * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonneg_left hf hL0).trans ?_
  refine (tail_generic hB j L ((1 + δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, heL]
  have hlog : 2 * δ / (δ + 2) ≤ L := Real.le_log_one_add_of_nonneg hδ0
  have h3 : δ + δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (δ + 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have key : δ - (1 + δ) * L ≤ -(δ ^ 2) / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)]
  nlinarith [mul_le_mul_of_nonneg_left key hμ0]

lemma exp_neg_le_quad {δ : ℝ} (hδ : 0 ≤ δ) : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hδ
  have h1 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-δ)
  have hpq : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by nlinarith [sq_nonneg (δ ^ 2)]
  have hp0 : 0 ≤ 1 - δ + δ ^ 2 / 2 := by nlinarith [sq_nonneg (δ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hq hp0, mul_le_mul_of_nonneg_left hpq hp.le]

theorem chernoff_lower {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (load f j : ℝ) ≤ (1 - δ) * ((n : ℝ) / B))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 2) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  refine (uprob_mono (F := fun f : Fin n → Fin B =>
      (-δ) * ((1 - δ) * μ) ≤ (-δ) * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonpos_left hf (by linarith)).trans ?_
  refine (tail_generic hB j (-δ) ((1 - δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have := exp_neg_le_quad hδ0
  nlinarith [mul_le_mul_of_nonneg_left this hμ0]

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)

lemma uprob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    uprob (fun ω => E ω ∨ F ω) ≤ uprob E + uprob F := by
  have := uprob_exists_le (fun (b : Bool) ω => if b then E ω else F ω)
  rw [Fintype.sum_bool] at this
  simp only [if_true, Bool.false_eq_true, if_false] at this
  refine le_trans (uprob_mono fun ω h => ?_) this
  rcases h with h | h
  · exact ⟨true, by simpa using h⟩
  · exact ⟨false, by simpa using h⟩

theorem max_load_real (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uprob (fun f : Fin n → Fin B =>
        ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|)
      ≤ 2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have he : Real.exp (-(δ ^ 2) * μ / 2) ≤ Real.exp (-(δ ^ 2) * μ / 3) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ δ ^ 2 * μ := by positivity
    linarith
  calc uprob (fun f : Fin n → Fin B => ∃ j, δ * μ < |(load f j : ℝ) - μ|)
      ≤ uprob (fun f : Fin n → Fin B => ∃ j,
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) := by
        apply uprob_mono
        rintro f ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rcases lt_abs.mp hj with h | h
        · left; linarith
        · right; linarith
    _ ≤ ∑ j : Fin B, uprob (fun f : Fin n → Fin B =>
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) :=
        uprob_exists_le (fun j f => (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ)
    _ ≤ ∑ _j : Fin B, 2 * Real.exp (-(δ ^ 2) * μ / 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (uprob_or_le _ _).trans ?_
        have h1 := chernoff_upper (n := n) hB δ hδ0 hδ1 j
        have h2 := chernoff_lower (n := n) hB δ hδ0 hδ1 j
        linarith
    _ = 2 * B * Real.exp (-(δ ^ 2) * μ / 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OptBinsSol

open OblivCircuit OptBins in
theorem solution (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uprob (fun f : Fin n → Fin B =>
        ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|)
      ≤ 2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) :=
  OptBinsSol.max_load_real n B hB δ hδ0 hδ1
