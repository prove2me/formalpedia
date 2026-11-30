-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_nature_best_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:41.292599+00:00
-- url     : https://prove2.me/submissions/8bcebc44-68f4-432c-b30b-469311289390

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_18.hex_30.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_worst_row
import Theorems.hex_62.hex_42.Thm_RobustOpt2009_RobustMDP_RobustDP_cost_eq_of_attaining
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation

open RobustOpt2009.RobustMDP in
theorem solution {m N : ℕ} (M : Robust.Model 2 m N)
    (u : Robust.Control 2 m N) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.policyValue M u (t.val + 1) 1 ≤ Robust.policyValue M u (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    (∀ t i a, P t i a ∈ M.rows t i a) ∧
      ∀ (t : ℕ) (q : Fin 2 → ℝ), (∀ i, 0 ≤ q i) →
        Robust.costFrom M.toData u P t q = ∑ i, q i * Robust.policyValue M u t i ∧
        IsGreatest (Set.range fun P' : Robust.Nature M => Robust.costFrom M.toData u P'.val t q)
          (Robust.costFrom M.toData u P t q) := by
  intro P
  have H := fun (t : Fin N) (i : Fin 2) (a : Fin m) =>
    RobustDP.interval_worst_row (pn t i a) (δ t i a) (hδ0 t i a) (hδ1 t i a) (hδ2 t i a)
      (Robust.policyValue M u (t.val + 1))
  have hP : ∀ t i a, P t i a ∈ M.rows t i a := fun t i a => by rw [hrows]; exact (H t i a).1
  refine ⟨hP, fun t q hq => ?_⟩
  have hatt : ∀ (t : Fin N) (i : Fin 2),
      IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * Robust.policyValue M u (t.val + 1) j) ''
        M.rows t i (u t i)) (∑ j, (⟨P, hP⟩ : Robust.Nature M).val t i (u t i) j *
          Robust.policyValue M u (t.val + 1) j) := by
    intro t i
    rw [hrows]; exact (H t i (u t i)).2
  have heq := RobustDP.cost_eq_of_attaining M u ⟨P, hP⟩ hatt t q
  refine ⟨heq, ?_⟩
  have hPE := RobustDP.policy_evaluation M u t q hq
  have : Robust.costFrom M.toData u P t q = Robust.costFrom M.toData u (⟨P, hP⟩ : Robust.Nature M).val t q := rfl
  rw [this, heq]
  exact hPE
