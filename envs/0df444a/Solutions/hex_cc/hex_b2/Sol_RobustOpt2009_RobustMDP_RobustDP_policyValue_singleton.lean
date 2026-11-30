-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policyValue_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:49.541431+00:00
-- url     : https://prove2.me/submissions/1332732f-6743-4a81-8845-84927acca72a

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (P : Robust.Transition n m N) (hrows : ∀ t i a, M.rows t i a = {P t i a}) :
    (∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.policyValue M u t i =
        M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
          ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * Robust.policyValue M u (t + 1) j) ∧
    (∀ t : ℕ, N ≤ t → Robust.policyValue M u t = M.terminal) := by
  constructor
  · intro t h i
    rw [Robust.policyValue, dif_pos h]
    unfold Robust.actionValue
    rw [hrows, Set.image_singleton, csSup_singleton]
  · intro t ht
    rw [Robust.policyValue, dif_neg (by omega)]
