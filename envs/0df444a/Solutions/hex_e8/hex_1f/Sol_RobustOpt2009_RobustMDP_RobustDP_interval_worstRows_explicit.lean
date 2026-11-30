-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_worstRows_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:25.455187+00:00
-- url     : https://prove2.me/submissions/8cdd237e-bdc9-4408-8833-3fbfc3f6ee01

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_18.hex_30.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_worst_row

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} (M : Robust.Model 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.robustValue M (t.val + 1) 1 ≤ Robust.robustValue M (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    ∃ hP : ∀ t i a, P t i a ∈ M.rows t i a, Robust.WorstRows M ⟨P, hP⟩ := by
  intro P
  have H := fun (t : Fin N) (i : Fin 2) (a : Fin m) =>
    RobustDP.interval_worst_row (pn t i a) (δ t i a) (hδ0 t i a) (hδ1 t i a) (hδ2 t i a)
      (Robust.robustValue M (t.val + 1))
  refine ⟨fun t i a => ?_, fun t i a => ?_⟩
  · rw [hrows]; exact (H t i a).1
  · rw [hrows]; exact (H t i a).2
