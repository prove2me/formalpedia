-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policyValue_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:37:21.093126+00:00
-- url     : https://prove2.me/submissions/d0062d5f-0e01-4a4e-8cd6-97b5dfb6a4d2

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_c9.hex_8b.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_row_max

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} (M : Robust.Model 2 m N) (u : Robust.Control 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (t : ℕ) (h : t < N) (i : Fin 2) :
    Robust.policyValue M u t i =
      M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
        (pn ⟨t, h⟩ i (u ⟨t, h⟩ i) * Robust.policyValue M u (t + 1) 0 +
          (1 - pn ⟨t, h⟩ i (u ⟨t, h⟩ i)) * Robust.policyValue M u (t + 1) 1 +
          δ ⟨t, h⟩ i (u ⟨t, h⟩ i) *
            |Robust.policyValue M u (t + 1) 0 - Robust.policyValue M u (t + 1) 1|) := by
  rw [Robust.policyValue, dif_pos h]
  unfold Robust.actionValue
  congr 1
  have H := (RobustDP.interval_row_max (pn ⟨t, h⟩ i (u ⟨t, h⟩ i)) (δ ⟨t, h⟩ i (u ⟨t, h⟩ i))
    (hδ0 _ _ _) (hδ1 _ _ _) (hδ2 _ _ _) (Robust.policyValue M u (t + 1))).2.2.2
  rw [hrows]
  exact H.csSup_eq
