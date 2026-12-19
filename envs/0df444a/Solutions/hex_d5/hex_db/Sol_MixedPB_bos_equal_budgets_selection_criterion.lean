-- Prove2me | solution 1 for MixedPB.bos_equal_budgets_selection_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:04:00.203693+00:00
-- url     : https://prove2.me/submissions/c1ee25a9-626b-4ced-bcd8-65a96ede6f9d

import Theorems.hex_5f.hex_eb.Thm_MixedPB_bos_equal_budgets_optimal_ratio

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β) (p : P) (α ρ : ℝ)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    ∀ q, AffordableAt I B S q → 0 < (supporters I q).card →
      (supporters I q).card * min 1 ((supporters I q).card * β / I.cost q) ≤
        (supporters I p).card * min 1 ((supporters I p).card * β / I.cost p) := by
  intro q hq hkq
  have hkp : 0 < (supporters I p).card := by
    rcases Nat.eq_zero_or_pos (supporters I p).card with h | h
    · exfalso
      obtain ⟨hα0, -, -, heq⟩ := hbos
      rw [Finset.card_eq_zero] at h
      rw [h, Finset.sum_empty] at heq
      have := I.cost_pos p
      have : 0 < α * I.cost p := mul_pos hα0 this
      linarith
    · exact h
  obtain ⟨hcq, -⟩ := bos_equal_budgets_optimal_ratio I β hβ q hkq
  have h1 := (bos_equal_budgets_optimal_ratio I β hβ p hkp).2 α ρ hbos
  have h2 := hmin q _ _ hq hcq
  set mp := min 1 ((supporters I p).card * β / I.cost p)
  set mq := min 1 ((supporters I q).card * β / I.cost q)
  have hmp : 0 < mp := lt_min one_pos (by have := I.cost_pos p; positivity)
  have hmq : 0 < mq := lt_min one_pos (by have := I.cost_pos q; positivity)
  have hkp' : (0 : ℝ) < (supporters I p).card := by exact_mod_cast hkp
  have hkq' : (0 : ℝ) < (supporters I q).card := by exact_mod_cast hkq
  have h3 : 1 / ((supporters I p).card * mp) ≤ 1 / ((supporters I q).card * mq) := by
    rw [div_div] at h2; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
  linarith
