-- Prove2me | solution 1 for ParallelLotteries.two_item_case_structure
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:28:35.239535+00:00
-- url     : https://prove2.me/submissions/181c5ff5-db39-4276-bc9b-addee4355092

import Mathlib
import Definitions.hex_df.hex_d4.Def_ParallelLotteries_Budget

namespace ParallelLotteries.TwoItemCase

/-- The vector with entries `a` at `i`, `b` at `j` and `0` elsewhere. -/
noncomputable def tv {n : ℕ} (i j : Fin n) (a b : ℝ) : Fin n → ℝ :=
  fun l => if l = i then a else if l = j then b else 0

lemma tv_i {n : ℕ} (i j : Fin n) (a b : ℝ) : tv i j a b i = a := by simp [tv]

lemma tv_j {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℝ) : tv i j a b j = b := by
  simp [tv, Ne.symm hij]

lemma sum_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ)
    (hf : ∀ l, l ≠ i → l ≠ j → f l = 0) : ∑ l, f l = f i + f j :=
  Fintype.sum_eq_add i j hij (fun l hl => hf l hl.1 hl.2)

lemma tv_zero {n : ℕ} (i j : Fin n) (a b : ℝ) (l : Fin n) (hi : l ≠ i) (hj : l ≠ j) :
    tv i j a b l = 0 := by simp [tv, hi, hj]

lemma tv_value {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℝ) (v : Fin n → ℝ) :
    ∑ l, tv i j a b l * v l = a * v i + b * v j := by
  rw [sum_two hij _ (fun l hi hj => by rw [tv_zero i j a b l hi hj, zero_mul]), tv_i, tv_j hij]

lemma cost_two {n k : ℕ} {i j : Fin n} (hij : i ≠ j) (p : Fin n → ℝ) (hp : ∀ l, 0 < p l)
    (w : Fin n → ℝ) (hw : ∀ l, l ≠ i → l ≠ j → w l = 0) :
    cost k p w = 1 / (k : ℝ) * (w i / p i + w j / p j) := by
  unfold cost
  rw [Finset.filter_true_of_mem (fun l _ => hp l)]
  rw [sum_two hij _ (fun l hi hj => by rw [hw l hi hj, zero_div])]

lemma tv_feasible {n k : ℕ} {i j : Fin n} (hij : i ≠ j) (p : Fin n → ℝ) (hp : ∀ l, 0 < p l)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hc : 1 / (k : ℝ) * (a / p i + b / p j) ≤ 1) : IsBudgetFeasible k p (tv i j a b) := by
  refine ⟨fun l => ?_, ?_, ?_⟩
  · unfold tv; split_ifs <;> constructor <;> linarith
  · rw [sum_two hij _ (fun l hi hj => tv_zero i j a b l hi hj), tv_i, tv_j hij]; exact hs
  · rw [cost_two hij p hp _ (fun l hi hj => tv_zero i j a b l hi hj), tv_i, tv_j hij]; exact hc

lemma support_tv_left {n : ℕ} {i j : Fin n} (_hij : i ≠ j) (a : ℝ) :
    (support (tv i j a 0)).card ≤ 1 := by
  refine (Finset.card_le_card (t := {i}) ?_).trans (by simp)
  intro l hl
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  by_contra h
  rw [Finset.mem_singleton] at h
  apply hl; unfold tv; simp [h]

lemma support_tv_right {n : ℕ} {i j : Fin n} (_hij : i ≠ j) (b : ℝ) :
    (support (tv i j 0 b)).card ≤ 1 := by
  refine (Finset.card_le_card (t := {j}) ?_).trans (by simp)
  intro l hl
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  by_contra h
  rw [Finset.mem_singleton] at h
  apply hl; unfold tv; split_ifs <;> simp_all

lemma conv2 (V x1 x2 α β : ℝ) (hV : 0 < V) (h1 : x1 < V) (h2 : x2 < V) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hs : α + β ≤ 1) (he : V = α * x1 + β * x2) : False := by
  rcases hα.eq_or_lt with h | h
  · subst h
    rcases hβ.eq_or_lt with h' | h'
    · subst h'; simp at he; linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h']
  · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hβ]

end ParallelLotteries.TwoItemCase

open ParallelLotteries ParallelLotteries.TwoItemCase in
theorem solution {n k : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ l, 0 < p l ∧ p l ≤ 1) (v y : Fin n → ℝ) (hy : IsBudgetOptimal k p v y)
    (hmin : ∀ z, IsBudgetOptimal k p v z → (support y).card ≤ (support z).card)
    (i j : Fin n) (hij : i ≠ j) (hsupp : support y = {i, j}) (hpij : p i ≤ p j) :
    p i < 1 / (k : ℝ) ∧ 1 / (k : ℝ) < p j ∧
    ∃ y' : Fin n → ℝ, IsBudgetOptimal k p v y' ∧ support y' = {i, j} ∧ y' i + y' j = 1 := by
  have hp0 : ∀ l, 0 < p l := fun l => (hp l).1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : (support y).card = 2 := by rw [hsupp]; exact Finset.card_pair hij
  have hyz : ∀ l, l ≠ i → l ≠ j → y l = 0 := by
    intro l hi hj
    by_contra h
    have : l ∈ support y := by simp [support, h]
    rw [hsupp] at this; simp [hi, hj] at this
  have hyi0 : y i ≠ 0 := by
    have : i ∈ support y := by rw [hsupp]; simp
    simpa [support] using this
  have hyj0 : y j ≠ 0 := by
    have : j ∈ support y := by rw [hsupp]; simp
    simpa [support] using this
  obtain ⟨⟨hbox, hsum, hcost⟩, hopt⟩ := hy
  have hyi : 0 < y i := lt_of_le_of_ne (hbox i).1 (Ne.symm hyi0)
  have hyj : 0 < y j := lt_of_le_of_ne (hbox j).1 (Ne.symm hyj0)
  rw [sum_two hij _ hyz] at hsum
  rw [cost_two hij p hp0 _ hyz] at hcost
  set V := y i * v i + y j * v j with hV
  have hval : ∀ z : Fin n → ℝ, ∑ l, z l * v l ≤ ∑ l, y l * v l ↔ ∑ l, z l * v l ≤ V := by
    intro z; rw [sum_two hij (fun l => y l * v l) (fun l hi hj => by simp [hyz l hi hj])]
  -- single-item feasible vectors are strictly worse than y
  have hF1 : ∀ a, 0 ≤ a → a ≤ 1 → 1 / (k : ℝ) * (a / p i) ≤ 1 → a * v i < V := by
    intro a ha0 ha1 hc
    by_contra hlt; push Not at hlt
    have hf := tv_feasible (k := k) hij p hp0 a 0 ha0 le_rfl (by linarith) (by simpa using hc)
    have hcz := hmin (tv i j a 0) ⟨hf, fun z hz => by
      rw [tv_value hij]; have := (hval z).1 (hopt z hz); linarith⟩
    have := support_tv_left hij a; omega
  have hF2 : ∀ b, 0 ≤ b → b ≤ 1 → 1 / (k : ℝ) * (b / p j) ≤ 1 → b * v j < V := by
    intro b hb0 hb1 hc
    by_contra hlt; push Not at hlt
    have hf := tv_feasible (k := k) hij p hp0 0 b le_rfl hb0 (by linarith) (by simpa using hc)
    have hcz := hmin (tv i j 0 b) ⟨hf, fun z hz => by
      rw [tv_value hij]; have := (hval z).1 (hopt z hz); linarith⟩
    have := support_tv_right hij b; omega
  set qi := (k : ℝ) * p i with hqi
  set qj := (k : ℝ) * p j with hqj
  have hqi0 : 0 < qi := mul_pos hkpos (hp0 i)
  have hqj0 : 0 < qj := mul_pos hkpos (hp0 j)
  have hdiv : ∀ x l, 1 / (k : ℝ) * (x / p l) = x / ((k : ℝ) * p l) := by
    intro x l; field_simp
  simp only [hdiv] at hF1 hF2
  rw [← hqi] at hF1; rw [← hqj] at hF2
  have hcost' : y i / qi + y j / qj ≤ 1 := by
    have : 1 / (k : ℝ) * (y i / p i + y j / p j) = y i / qi + y j / qj := by
      rw [hqi, hqj]; field_simp
    linarith
  have hlt_iff : ∀ x : ℝ, x < 1 / (k : ℝ) ↔ (k : ℝ) * x < 1 := by
    intro x; rw [lt_div_iff₀ hkpos]; constructor <;> intro h <;> linarith
  have hgt_iff : ∀ x : ℝ, 1 / (k : ℝ) < x ↔ 1 < (k : ℝ) * x := by
    intro x; rw [div_lt_iff₀ hkpos]; constructor <;> intro h <;> linarith
  have hqij : qi ≤ qj := mul_le_mul_of_nonneg_left hpij hkpos.le
  -- (53), first part
  have h53a : qi < 1 := by
    by_contra hge; push Not at hge
    have hqj1 : 1 ≤ qj := hge.trans hqij
    set s := y i + y j
    rcases le_total (v j) (v i) with hv | hv
    · have := hF1 s (by positivity) hsum (by
        rw [div_le_one hqi0]; linarith)
      nlinarith
    · have := hF2 s (by positivity) hsum (by
        rw [div_le_one hqj0]; linarith)
      nlinarith
  -- (53), second part
  have h53b : 1 < qj := by
    by_contra hge; push Not at hge
    set B := y i / qi + y j / qj
    have hB0 : 0 ≤ B := by positivity
    have hVeq : V = (y i / qi) * (qi * v i) + (y j / qj) * (qj * v j) := by
      rw [hV]; field_simp
    rcases le_total (qj * v j) (qi * v i) with hv | hv
    · have := hF1 (B * qi) (by positivity) (by nlinarith) (by
        rw [mul_div_assoc, div_self hqi0.ne', mul_one]; exact hcost')
      have : V ≤ B * (qi * v i) := by
        rw [hVeq]; nlinarith [div_nonneg hyi.le hqi0.le, div_nonneg hyj.le hqj0.le]
      nlinarith
    · have := hF2 (B * qj) (by positivity) (by nlinarith) (by
        rw [mul_div_assoc, div_self hqj0.ne', mul_one]; exact hcost')
      have : V ≤ B * (qj * v j) := by
        rw [hVeq]; nlinarith [div_nonneg hyi.le hqi0.le, div_nonneg hyj.le hqj0.le]
      nlinarith
  refine ⟨(hlt_iff _).2 h53a, (hgt_iff _).2 h53b, ?_⟩
  -- (54): the vertex P of the two-item polygon
  have hd : 0 < qj - qi := by linarith
  set a' := qi * (qj - 1) / (qj - qi) with ha'
  set b' := qj * (1 - qi) / (qj - qi) with hb'
  have ha'0 : 0 < a' := by rw [ha']; apply div_pos _ hd; nlinarith
  have hb'0 : 0 < b' := by rw [hb']; apply div_pos _ hd; nlinarith
  have hab : a' + b' = 1 := by rw [ha', hb']; field_simp; ring
  have hcab : a' / qi + b' / qj = 1 := by rw [ha', hb']; field_simp; ring
  clear_value a' b'
  have hfeas := tv_feasible (k := k) hij p hp0 a' b' ha'0.le hb'0.le hab.le (by
    rw [mul_add, hdiv, hdiv, ← hqi, ← hqj, hcab])
  have hV0 : 0 < V := by simpa using hF1 0 le_rfl zero_le_one (by simp)
  have hA : qi * v i < V := hF1 qi hqi0.le h53a.le (by rw [div_self hqi0.ne'])
  have hBv : v j < V := by
    simpa using hF2 1 zero_le_one le_rfl (by rw [div_le_one hqj0]; exact h53b.le)
  set Pv := a' * v i + b' * v j with hPv
  have hVP : V ≤ Pv := by
    by_contra hlt; push Not at hlt
    rcases le_total (a' * y j) (b' * y i) with hside | hside
    · -- y = α A + β P
      refine conv2 V (qi * v i) Pv ((y i - a' * (y j / b')) / qi) (y j / b') hV0 hA hlt ?_
        (div_nonneg hyj.le hb'0.le) ?_ ?_
      · apply div_nonneg _ hqi0.le
        rw [mul_div_assoc', sub_nonneg, div_le_iff₀ hb'0]; linarith
      · have : (y i - a' * (y j / b')) / qi + y j / b' = y i / qi + y j / qj := by
          have hb : 1 - a' / qi = b' / qj := by linarith
          have e : (y i - a' * (y j / b')) / qi + y j / b' =
              y i / qi + (y j / b') * (1 - a' / qi) := by ring
          rw [e, hb]; field_simp
        linarith
      · rw [hV, hPv]; field_simp; ring
    · -- y = β P + γ B
      refine conv2 V Pv (v j) (y i / a') (y j - b' * (y i / a')) hV0 hlt hBv
        (div_nonneg hyi.le ha'0.le) ?_ ?_ ?_
      · rw [mul_div_assoc', sub_nonneg, div_le_iff₀ ha'0]; linarith
      · have : y i / a' + (y j - b' * (y i / a')) = y i + y j := by
          rw [show b' = 1 - a' by linarith]; field_simp; ring
        linarith
      · rw [hV, hPv]; field_simp; ring
  refine ⟨tv i j a' b', ⟨hfeas, fun z hz => ?_⟩, ?_, ?_⟩
  · rw [tv_value hij]; have := (hval z).1 (hopt z hz); linarith
  · ext l
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hi : l = i
    · subst hi; simp [tv_i, ha'0.ne']
    · by_cases hj : l = j
      · subst hj; simp [tv_j hij, hb'0.ne', hi]
      · simp [tv_zero i j a' b' l hi hj, hi, hj]
  · rw [tv_i, tv_j hij, hab]
