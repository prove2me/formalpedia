-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_level_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:36:47.348298+00:00
-- url     : https://prove2.me/submissions/8ea0486c-7c51-4385-af7f-c9b2fbf2e03f

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows
import Theorems.hex_b6.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_kl_models_zero_radius
import Theorems.hex_b1.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_singleton

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (q : Robust.Transition n m N)
    (hq : ∀ t i a, q t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < q t i a j)
    (ρ ρ' : Fin N → Fin n → Fin m → ℝ) (hρ : ∀ t i a, ρ t i a ≤ ρ' t i a)
    (hM : ∀ t i a, M.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q t i a j) ≤ ρ t i a})
    (hM' : ∀ t i a, M'.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q t i a j) ≤ ρ' t i a}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    ((∀ t i a, ρ t i a = 0) → ∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, q ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) := by
  constructor
  · have hsub : ∀ t i a, M.rows t i a ⊆ M'.rows t i a := by
      intro t i a p hp
      rw [hM] at hp; rw [hM']
      exact ⟨hp.1, le_trans hp.2 (hρ t i a)⟩
    exact (RobustDP.value_mono_rows M M' hD hsub).1
  · intro h0
    have hsing : ∀ t i a, M.rows t i a = {q t i a} := by
      intro t i a
      rw [hM, h0]
      exact (RobustDP.kl_models_zero_radius (q t i a) (hq t i a) (hqpos t i a)).2
    exact (RobustDP.robustValue_singleton M q hsing).1
