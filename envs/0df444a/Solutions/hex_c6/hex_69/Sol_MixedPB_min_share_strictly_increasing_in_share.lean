-- Prove2me | solution 1 for MixedPB.min_share_strictly_increasing_in_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:58:58.725154+00:00
-- url     : https://prove2.me/submissions/ee0ec3bb-6aca-49fd-88e8-4a689f653885

import Theorems.hex_bc.hex_81.Thm_MixedPB_rebalanced_profile_is_water_filling
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : 0 ≤ α) (hαα' : α < α') (π b b' : Fin n → ℝ)
    (s s' : ℝ)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π b')
    (hs : IsMinimumVoterBudgetShare I π b s) (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s < s' := by
  have hα' : 0 ≤ α' := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hsum := hb.1.2
  have hsum' := hb'.1.2
  obtain ⟨L, hL, hLmin⟩ := rebalanced_profile_is_water_filling I α hα π b hb
  obtain ⟨L', hL', hL'min⟩ := rebalanced_profile_is_water_filling I α' hα' π b' hb'
  have uniqMin : ∀ (c : Fin n → ℝ) (x y : ℝ), IsMinimumEndowment π c x →
      IsMinimumEndowment π c y → x = y := by
    intro c x y ⟨h1, k, hk⟩ ⟨h2, k', hk'⟩
    have := h1 k'; have := h2 k; linarith
  obtain ⟨M, hM, rfl⟩ := hs
  obtain ⟨M', hM', rfl⟩ := hs'
  have e1 := uniqMin _ _ _ hM hLmin
  have e2 := uniqMin _ _ _ hM' hL'min
  subst e1; subst e2
  have hlt : M < M' := by
    by_contra hge
    push Not at hge
    -- then b' ≤ b pointwise
    have hle : ∀ i, b' i ≤ b i := fun i => by
      rw [hL i, hL' i]; exact max_le_max le_rfl (by linarith)
    have : ∑ i, b' i ≤ ∑ i, b i := Finset.sum_le_sum (fun i _ => hle i)
    nlinarith
  have : M * n < M' * n := mul_lt_mul_of_pos_right hlt hn
  exact div_lt_div_of_pos_right this hB
