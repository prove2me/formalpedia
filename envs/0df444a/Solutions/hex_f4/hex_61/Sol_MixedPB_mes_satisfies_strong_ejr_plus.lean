-- Prove2me | solution 1 for MixedPB.mes_satisfies_strong_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:02:03.672872+00:00
-- url     : https://prove2.me/submissions/d4d936cb-f0fe-4361-8e66-81c20aea1b00

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Theorems.hex_ce.hex_d6.Thm_MixedPB_mes_strong_ejr_plus_core

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsMESOutcome I G.μ ∅ (fun _ => α * I.budget / n) Pstar) :
    StrongEJRPlus I G α Pstar := by
  obtain ⟨u, hrun, hterm, rfl⟩ := h
  intro p hp N' hne
  by_contra hall
  push Not at hall
  have hb0 : ∀ _i : Fin n, 0 ≤ α * I.budget / n := fun _ =>
    div_nonneg (mul_nonneg hα I.budget_pos.le) (Nat.cast_nonneg n)
  refine MixedPB.mes_strong_ejr_plus_core I G.μ G.positive ∅ _ hb0 u hrun hterm p hp N' hne ?_
  intro i hi
  have h1 := hall i hi
  rw [Finset.sdiff_empty]
  unfold voterSatisfaction
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  unfold strongEJRTerm at h1
  exact h1
