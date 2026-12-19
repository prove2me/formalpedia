-- Prove2me | solution 1 for MixedPB.bos_selection_ratios_nondecreasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:19:04.504508+00:00
-- url     : https://prove2.me/submissions/3bc37aa1-5c50-4b6e-9c68-81dc9f48c991

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (p q : P)
    (α ρ α' ρ' : ℝ) (hb : ∀ i, 0 ≤ b i)
    (haff : AffordableAt I B S p) (hbos : BOSAffordable I b p α ρ)
    (hmin : ∀ r α'' ρ'', AffordableAt I B S r → BOSAffordable I b r α'' ρ'' →
      ρ / α ≤ ρ'' / α'')
    (haff' : AffordableAt I B (insert p S) q)
    (hbos' : BOSAffordable I (bosUpdate I b p ρ) q α' ρ') :
    ρ / α ≤ ρ' / α' := by
  obtain ⟨hpS, hpB⟩ := haff
  obtain ⟨hqS', hqB⟩ := haff'
  obtain ⟨hα0, hα1, hρ0, -⟩ := hbos
  obtain ⟨hα'0, hα'1, hρ'0, heq'⟩ := hbos'
  have hqS : q ∉ S := fun h => hqS' (Finset.mem_insert_of_mem h)
  have hcost : costSet I (insert p S) = costSet I S + I.cost p := by
    unfold costSet; rw [Finset.sum_insert hpS]; ring
  have hq : AffordableAt I B S q := by
    refine ⟨hqS, ?_⟩
    have := I.cost_pos p
    rw [hcost] at hqB; linarith
  have hcq := I.cost_pos q
  have hcp := I.cost_pos p
  set c := I.cost q with hc
  set g : ℝ → ℝ := fun y => ∑ i ∈ supporters I q, min (b i) (y * c) with hg
  set x := α' * ρ' with hx
  have hx0 : 0 ≤ x := mul_nonneg hα'0.le hρ'0
  -- budgets only decrease
  have hdec : ∀ i, bosUpdate I b p ρ i ≤ b i := by
    intro i; unfold bosUpdate; split_ifs
    · exact max_le (hb i) (by nlinarith)
    · exact le_rfl
  have hle : α' * c ≤ g x := by
    rw [heq']
    apply Finset.sum_le_sum; intro i _
    rw [show α' * ρ' * I.cost q = x * c by rw [hx, hc]]
    exact min_le_min (hdec i) le_rfl
  have hratio' : ρ' / α' = x / α' ^ 2 := by
    rw [hx]; field_simp
  have hgoal : ∀ α'' ρ'', BOSAffordable I b q α'' ρ'' → ρ'' / α'' ≤ ρ' / α' →
      ρ / α ≤ ρ' / α' := fun α'' ρ'' h hh => le_trans (hmin q α'' ρ'' hq h) hh
  by_cases hcase : g x ≤ c
  · set a := g x / c with ha
    have ha0 : α' ≤ a := by rw [ha, le_div_iff₀ hcq]; linarith
    have hapos : 0 < a := lt_of_lt_of_le hα'0 ha0
    have ha1 : a ≤ 1 := by rw [ha, div_le_one hcq]; exact hcase
    refine hgoal a (x / a) ⟨hapos, ha1, div_nonneg hx0 hapos.le, ?_⟩ ?_
    · have : a * (x / a) * I.cost q = x * c := by rw [hc]; field_simp
      rw [this, ha, ← hc, div_mul_cancel₀ _ hcq.ne']
    · rw [hratio', div_div, ← sq]
      apply div_le_div_of_nonneg_left hx0 (by positivity)
      exact pow_le_pow_left₀ hα'0.le ha0 2
  · push Not at hcase
    have hcont : Continuous g := by
      rw [hg]; fun_prop
    have hg0 : g 0 = 0 := by
      rw [hg]; simp only [zero_mul]
      apply Finset.sum_eq_zero; intro i _; exact min_eq_right (hb i)
    obtain ⟨y, ⟨hy0, hyx⟩, hgy⟩ :=
      intermediate_value_Icc hx0 hcont.continuousOn ⟨by rw [hg0]; exact hcq.le, hcase.le⟩
    refine hgoal 1 y ⟨one_pos, le_rfl, hy0, ?_⟩ ?_
    · rw [one_mul, one_mul]; exact hgy.symm
    · rw [div_one, hratio']
      rw [le_div_iff₀ (by positivity)]
      have : α' ^ 2 ≤ 1 := by nlinarith
      nlinarith
