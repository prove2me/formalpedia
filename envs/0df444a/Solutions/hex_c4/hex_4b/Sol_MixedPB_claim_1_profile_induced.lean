-- Prove2me | solution 1 for MixedPB.claim_1_profile_induced
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:22.274375+00:00
-- url     : https://prove2.me/submissions/d8fd43e1-0370-44c4-ab36-baa22bbf92c0

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α αM B_MES : ℝ) (P₀ : Finset P)
    (hαB : α * I.budget = B_MES - costSet I P₀)
    (b : Fin n → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hbup : ∀ i, b i ≤ αM * I.budget / n)
    (hbsum : ∑ i, b i = α * I.budget)
    (hαM : α ≤ αM) (hαM' : αM ≤ B_MES / I.budget) :
    ∃ π : Fin n → ℝ, PaymentFeasible I P₀ π ∧ IsRebalanced I α π b ∧
      IsMinimumVoterBudgetShare I π b αM := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set L : ℝ := αM * I.budget / n with hLdef
  have hnL : (n : ℝ) * L = αM * I.budget := by rw [hLdef]; field_simp
  have hαMB : αM * I.budget ≤ B_MES := by rwa [le_div_iff₀ hB] at hαM'
  have i0 : Fin n := ⟨0, I.n_pos⟩
  refine ⟨fun i => L - b i, ⟨fun i => by linarith [hbup i], ?_⟩, ⟨⟨hb0, hbsum⟩, L,
    ⟨fun i => by simp, i0, by simp⟩, ?_⟩, ⟨L, ⟨fun i => by simp, i0, by simp⟩, ?_⟩⟩
  · rw [Finset.sum_sub_distrib, hbsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · intro b' L' ⟨_, hb'sum⟩ ⟨hL', _⟩
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (L - b i) + b' i) L' (fun i _ => hL' i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, hbsum, hb'sum] at this
    nlinarith
  · rw [hLdef]; field_simp
