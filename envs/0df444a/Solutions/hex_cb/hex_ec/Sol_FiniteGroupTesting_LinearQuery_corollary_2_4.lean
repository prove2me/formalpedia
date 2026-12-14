-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.corollary_2_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:11:34.591888+00:00
-- url     : https://prove2.me/submissions/109b8d08-0947-439a-9749-6f55bdbcaba1

import Definitions.hex_9c.hex_7e.Def_FiniteGroupTesting_LinearQuery_RandomCayley

set_option autoImplicit false

open FiniteGroupTesting.LinearQuery

namespace P2M_cbec6079

section Words
variable {H : Type}

def word : {k : ℕ} → (Fin k → H) → (Fin k → Bool) → List H
  | 0, _, _ => []
  | _+1, a, ε => (if ε 0 then [a 0] else []) ++ word (Fin.tail a) (Fin.tail ε)

def sp [Group H] {k : ℕ} (a : Fin k → H) (ε : Fin k → Bool) : H := (word a ε).prod

lemma word_cons {k : ℕ} (a₀ : H) (a : Fin k → H) (e₀ : Bool) (e : Fin k → Bool) :
    word (Fin.cons a₀ a : Fin (k+1) → H) (Fin.cons e₀ e : Fin (k+1) → Bool) =
      (if e₀ then [a₀] else []) ++ word a e := by
  simp [word, Fin.tail_cons]

lemma sp_cons [Group H] {k : ℕ} (a₀ : H) (a : Fin k → H) (e₀ : Bool) (e : Fin k → Bool) :
    sp (Fin.cons a₀ a : Fin (k+1) → H) (Fin.cons e₀ e : Fin (k+1) → Bool) =
      (if e₀ then a₀ else 1) * sp a e := by
  unfold sp
  rw [word_cons, List.prod_append]
  cases e₀ <;> simp

lemma word_length : ∀ {k : ℕ} (a : Fin k → H) (ε : Fin k → Bool), (word a ε).length ≤ k
  | 0, _, _ => by simp [word]
  | k+1, a, ε => by
    have := word_length (Fin.tail a) (Fin.tail ε)
    simp only [word, List.length_append]
    split <;> simp <;> omega

lemma word_mem : ∀ {k : ℕ} (a : Fin k → H) (ε : Fin k → Bool) (s : H),
    s ∈ word a ε → ∃ i, s = a i
  | 0, _, _, s, h => by simp [word] at h
  | k+1, a, ε, s, h => by
    simp only [word, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; exact ⟨0, h⟩
      · simp at h
    · obtain ⟨i, hi⟩ := word_mem (Fin.tail a) (Fin.tail ε) s h
      exact ⟨i.succ, hi⟩

end Words

lemma sum_fun_succ {α : Type} [Fintype α] {k : ℕ} {M : Type} [AddCommMonoid M]
    (f : (Fin (k+1) → α) → M) :
    ∑ a, f a = ∑ a₀ : α, ∑ a' : Fin k → α, f (Fin.cons a₀ a') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun p => rfl)).symm

section Counting
variable {H : Type} [Group H] [Fintype H] [DecidableEq H]

lemma count_ne : ∀ {k : ℕ} (ε ε' : Fin k → Bool), ε ≠ ε' →
    (Fintype.card H : ℝ) * ∑ a : Fin k → H, (if sp a ε = sp a ε' then (1:ℝ) else 0) =
      (Fintype.card H : ℝ) ^ k
  | 0, ε, ε', h => absurd (Subsingleton.elim ε ε') h
  | k+1, ε, ε', h => by
    rw [← Fin.cons_self_tail ε, ← Fin.cons_self_tail ε'] at h ⊢
    rw [sum_fun_succ]
    simp only [sp_cons]
    by_cases h0 : ε 0 = ε' 0
    · have he : Fin.tail ε ≠ Fin.tail ε' := by
        intro he; apply h; rw [h0, he]
      have IH := count_ne (Fin.tail ε) (Fin.tail ε') he
      rw [h0]
      have hc : ∀ (a₀ : H) (a' : Fin k → H),
          ((if ε' 0 then a₀ else 1) * sp a' (Fin.tail ε) =
            (if ε' 0 then a₀ else 1) * sp a' (Fin.tail ε')) ↔
          sp a' (Fin.tail ε) = sp a' (Fin.tail ε') := fun a₀ a' => mul_left_cancel_iff
      simp only [hc]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ, ← IH]
      ring
    · rw [Finset.sum_comm]
      have hinner : ∀ a' : Fin k → H,
          ∑ a₀ : H, (if (if ε 0 then a₀ else 1) * sp a' (Fin.tail ε) =
            (if ε' 0 then a₀ else 1) * sp a' (Fin.tail ε') then (1:ℝ) else 0) = 1 := by
        intro a'
        cases h1 : ε 0 <;> cases h2 : ε' 0
        · exact absurd (h1.trans h2.symm) h0
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          have : ∀ a₀ : H, (sp a' (Fin.tail ε) = a₀ * sp a' (Fin.tail ε')) ↔
              a₀ = sp a' (Fin.tail ε) * (sp a' (Fin.tail ε'))⁻¹ := by
            intro a₀
            rw [eq_mul_inv_iff_mul_eq, eq_comm]
          simp only [this]
          simp
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          have : ∀ a₀ : H, (a₀ * sp a' (Fin.tail ε) = sp a' (Fin.tail ε')) ↔
              a₀ = sp a' (Fin.tail ε') * (sp a' (Fin.tail ε))⁻¹ := by
            intro a₀
            rw [eq_mul_inv_iff_mul_eq]
          simp only [this]
          simp
        · exact absurd (h1.trans h2.symm) h0
      simp only [hinner]
      simp
      ring

noncomputable def cR {k : ℕ} (a : Fin k → H) (x : H) : ℝ :=
  ∑ ε : Fin k → Bool, if sp a ε = x then (1:ℝ) else 0

lemma sum_cR {k : ℕ} (a : Fin k → H) : ∑ x, cR a x = 2 ^ k := by
  unfold cR
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma sum_cR_sq {k : ℕ} (a : Fin k → H) :
    ∑ x, cR a x ^ 2 =
      ∑ ε : Fin k → Bool, ∑ ε' : Fin k → Bool, if sp a ε = sp a ε' then (1:ℝ) else 0 := by
  unfold cR
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ε' _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

lemma total {k : ℕ} : (Fintype.card H : ℝ) * ∑ a : Fin k → H, ∑ x, cR a x ^ 2 =
    4 ^ k * (Fintype.card H : ℝ) ^ k +
      2 ^ k * ((Fintype.card H : ℝ) ^ (k+1) - (Fintype.card H : ℝ) ^ k) := by
  simp only [sum_cR_sq]
  rw [Finset.sum_comm]
  have hswap : ∀ ε : Fin k → Bool,
      ∑ a : Fin k → H, ∑ ε' : Fin k → Bool, (if sp a ε = sp a ε' then (1:ℝ) else 0) =
        ∑ ε' : Fin k → Bool, ∑ a : Fin k → H, (if sp a ε = sp a ε' then (1:ℝ) else 0) :=
    fun ε => Finset.sum_comm
  have hmul : (Fintype.card H : ℝ) * ∑ ε : Fin k → Bool, ∑ ε' : Fin k → Bool,
      ∑ a : Fin k → H, (if sp a ε = sp a ε' then (1:ℝ) else 0) =
      ∑ ε : Fin k → Bool, ∑ ε' : Fin k → Bool,
        (Fintype.card H : ℝ) * ∑ a : Fin k → H, (if sp a ε = sp a ε' then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.mul_sum]
  simp only [hswap]
  rw [hmul]
  have hterm : ∀ ε ε' : Fin k → Bool,
      (Fintype.card H : ℝ) * ∑ a : Fin k → H, (if sp a ε = sp a ε' then (1:ℝ) else 0) =
        (Fintype.card H : ℝ) ^ k +
          (if ε = ε' then (Fintype.card H : ℝ) ^ (k+1) - (Fintype.card H : ℝ) ^ k else 0) := by
    intro ε ε'
    by_cases h : ε = ε'
    · subst h
      simp
      ring
    · rw [count_ne ε ε' h, if_neg h, add_zero]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4]
  ring

lemma per_a {k : ℕ} (a : Fin k → H) :
    (if ¬ (∀ x, ∃ ε, sp a ε = x) then (4:ℝ) ^ k else 0) ≤
      (Fintype.card H : ℝ) ^ 2 * ∑ x, cR a x ^ 2 - (Fintype.card H : ℝ) * 4 ^ k := by
  have h4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have key : (Fintype.card H : ℝ) ^ 2 * ∑ x, cR a x ^ 2 - (Fintype.card H : ℝ) * 4 ^ k =
      ∑ x, ((Fintype.card H : ℝ) * cR a x - 2 ^ k) ^ 2 := by
    have h1 := sum_cR a
    have hexp : ∀ x, ((Fintype.card H : ℝ) * cR a x - 2 ^ k) ^ 2 =
        (Fintype.card H : ℝ) ^ 2 * cR a x ^ 2 - (2 * (Fintype.card H : ℝ) * 2 ^ k) * cR a x +
          2 ^ k * 2 ^ k := by
      intro x; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h4]
    ring
  rw [key]
  by_cases hgood : ∀ x, ∃ ε, sp a ε = x
  · rw [if_neg (not_not_intro hgood)]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · rw [if_pos hgood]
    push Not at hgood
    obtain ⟨x, hx⟩ := hgood
    have hc : cR a x = 0 := by
      unfold cR
      apply Finset.sum_eq_zero
      intro ε _
      simp [hx ε]
    calc (4:ℝ) ^ k = ((Fintype.card H : ℝ) * cR a x - 2 ^ k) ^ 2 := by rw [hc, h4]; ring
      _ ≤ ∑ x, ((Fintype.card H : ℝ) * cR a x - 2 ^ k) ^ 2 :=
        Finset.single_le_sum (f := fun x => ((Fintype.card H : ℝ) * cR a x - 2 ^ k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

lemma bad_bound {k : ℕ} :
    (2:ℝ) ^ k * ((Finset.univ.filter (fun a : Fin k → H => ¬ ∀ x, ∃ ε, sp a ε = x)).card : ℝ) ≤
      (Fintype.card H : ℝ) ^ (k+1) * (Fintype.card H - 1) := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → H)))
    (fun a _ => per_a (H := H) a)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
  have ht := total (H := H) (k := k)
  have h4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have e2 : (Fintype.card H : ℝ) ^ 2 * ∑ a : Fin k → H, ∑ x, cR a x ^ 2 =
      (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * ∑ a : Fin k → H, ∑ x, cR a x ^ 2) := by
    ring
  rw [e2, ht] at hsum
  rw [h4] at hsum
  have h2pos : (0:ℝ) < 2 ^ k := by positivity
  push_cast at hsum
  have : (2:ℝ) ^ k * ((2:ℝ) ^ k *
      ((Finset.univ.filter (fun a : Fin k → H => ¬ ∀ x, ∃ ε, sp a ε = x)).card : ℝ)) ≤
      (2:ℝ) ^ k * ((Fintype.card H : ℝ) ^ (k+1) * (Fintype.card H - 1)) := by
    have e : (Fintype.card H : ℝ) * (2 ^ k * 2 ^ k * (Fintype.card H : ℝ) ^ k +
        2 ^ k * ((Fintype.card H : ℝ) ^ (k+1) - (Fintype.card H : ℝ) ^ k)) -
        (Fintype.card H : ℝ) ^ k * ((Fintype.card H : ℝ) * (2 ^ k * 2 ^ k)) =
        2 ^ k * ((Fintype.card H : ℝ) ^ (k+1) * (Fintype.card H - 1)) := by ring
    rw [← e]
    linarith
  exact le_of_mul_le_mul_left this h2pos

end Counting

end P2M_cbec6079

namespace P2M_cbec6079

section Final
variable {H : Type} [Group H] [Fintype H] [DecidableEq H]

lemma prob_good {k : ℕ} (hk : Fintype.card H = 1 ∨ 3 * (Fintype.card H : ℝ) ^ 2 ≤ 2 ^ k) :
    (2/3 : ℝ) * (Fintype.card H : ℝ) ^ k ≤
      ((Finset.univ.filter (fun a : Fin k → H => ∀ x, ∃ ε, sp a ε = x)).card : ℝ) := by
  have hGB := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k → H))) (fun a => ∀ x, ∃ ε, sp a ε = x)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hGB
  have hGB' : ((Finset.univ.filter (fun a : Fin k → H => ∀ x, ∃ ε, sp a ε = x)).card : ℝ) +
      ((Finset.univ.filter (fun a : Fin k → H => ¬ ∀ x, ∃ ε, sp a ε = x)).card : ℝ) =
      (Fintype.card H : ℝ) ^ k := by exact_mod_cast hGB
  have hbad := bad_bound (H := H) (k := k)
  set B := ((Finset.univ.filter (fun a : Fin k → H => ¬ ∀ x, ∃ ε, sp a ε = x)).card : ℝ)
    with hBdef
  set G := ((Finset.univ.filter (fun a : Fin k → H => ∀ x, ∃ ε, sp a ε = x)).card : ℝ)
    with hGdef
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have hnk : (0:ℝ) ≤ (Fintype.card H : ℝ) ^ k := by positivity
  have h2pos : (0:ℝ) < 2 ^ k := by positivity
  rcases hk with h1 | h3
  · rw [h1] at hbad hGB'
    push_cast at hbad hGB'
    have : B = 0 := by nlinarith
    rw [h1]
    push_cast
    nlinarith
  · have hn : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
    have h1' : 3 * (Fintype.card H : ℝ) ^ 2 * B ≤ 2 ^ k * B := mul_le_mul_of_nonneg_right h3 hB0
    have h2' : (Fintype.card H : ℝ) ^ (k+1) * (Fintype.card H - 1) ≤
        (Fintype.card H : ℝ) ^ k * (Fintype.card H : ℝ) ^ 2 := by
      have e : (Fintype.card H : ℝ) ^ (k+1) * (Fintype.card H - 1) =
          (Fintype.card H : ℝ) ^ k * (Fintype.card H : ℝ) ^ 2 - (Fintype.card H : ℝ) ^ (k+1) := by
        ring
      rw [e]
      have : 0 ≤ (Fintype.card H : ℝ) ^ (k+1) := by positivity
      linarith
    have h3' : (3 * B) * (Fintype.card H : ℝ) ^ 2 ≤
        (Fintype.card H : ℝ) ^ k * (Fintype.card H : ℝ) ^ 2 := by nlinarith
    have h4' : 3 * B ≤ (Fintype.card H : ℝ) ^ k := le_of_mul_le_mul_right h3' (by positivity)
    linarith

end Final

end P2M_cbec6079

open P2M_cbec6079 in
theorem solution :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ (H : Type) [Group H] [Fintype H],
      (2/3 : ℝ) ≤ uniformProbability
        (fun a : Fin ⌈c₀ * Real.log (Fintype.card H)⌉₊ → H =>
          ShortWords a (c₁ * Real.log (Fintype.card H))) := by
  refine ⟨8, 10, by norm_num, by norm_num, ?_⟩
  intro H _ _
  classical
  have hn1 : 1 ≤ Fintype.card H := Fintype.card_pos
  have hconst : (Fintype.card H = 1 ∨
      3 * (Fintype.card H : ℝ) ^ 2 ≤ 2 ^ ⌈8 * Real.log (Fintype.card H)⌉₊) ∧
      ((⌈8 * Real.log (Fintype.card H)⌉₊ : ℕ) : ℝ) ≤ 10 * Real.log (Fintype.card H) := by
    rcases Nat.lt_or_ge (Fintype.card H) 2 with h | h
    · have h1 : Fintype.card H = 1 := by omega
      refine ⟨Or.inl h1, ?_⟩
      rw [h1]
      simp
    · have ht : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      have hL : Real.log 2 ≤ Real.log (Fintype.card H) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h)
      have hk8 : 8 * Real.log (Fintype.card H) ≤ (⌈8 * Real.log (Fintype.card H)⌉₊ : ℝ) :=
        Nat.le_ceil _
      refine ⟨Or.inr ?_, ?_⟩
      · have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
          have : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow] at this
          push_cast at this
          linarith
        have hn0 : (0:ℝ) < Fintype.card H := by positivity
        rw [← Real.log_le_log_iff (by positivity) (by positivity)]
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        have h_a : 0 ≤ ((⌈8 * Real.log (Fintype.card H)⌉₊ : ℝ) - 8 * Real.log (Fintype.card H)) *
            Real.log 2 := mul_nonneg (by linarith) (by linarith)
        have h_b : 0 ≤ (Real.log (Fintype.card H) - Real.log 2) * (4 * Real.log 2 - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have h_c : 0 ≤ Real.log 2 * (2 * Real.log 2 - 1) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [h_a, h_b, h_c]
      · have hc := Nat.ceil_lt_add_one (R := ℝ) (a := 8 * Real.log (Fintype.card H))
          (by linarith)
        linarith
  obtain ⟨hk, hkL⟩ := hconst
  have hgood := prob_good (H := H) hk
  unfold uniformProbability
  rw [le_div_iff₀ (by positivity), Fintype.card_fun, Fintype.card_fin]
  push_cast
  refine hgood.trans ?_
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun a _ ha => by
    intro x
    obtain ⟨ε, hε⟩ := ha x
    refine ⟨word a ε, ?_, hε, ?_⟩
    · have := word_length a ε
      calc ((word a ε).length : ℝ) ≤ (⌈8 * Real.log (Fintype.card H)⌉₊ : ℕ) := by
            exact_mod_cast this
        _ ≤ 10 * Real.log (Fintype.card H) := hkL
    · intro s hs
      obtain ⟨i, hi⟩ := word_mem a ε s hs
      exact ⟨i, Or.inl hi⟩))
