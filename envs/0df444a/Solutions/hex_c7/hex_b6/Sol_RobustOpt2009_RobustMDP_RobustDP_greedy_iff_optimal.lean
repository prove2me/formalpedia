-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.greedy_iff_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:32.164075+00:00
-- url     : https://prove2.me/submissions/d3898cdc-3dd0-42cd-8871-0def7b62499e

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_0d.hex_35.Thm_RobustOpt2009_RobustMDP_RobustDP_robust_value_vs_policy_value

namespace RDPGreedy
open RobustOpt2009.RobustMDP

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

end RDPGreedy

open RobustOpt2009.RobustMDP RDPGreedy in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N) :
    Robust.Greedy M u ↔ ∀ t : ℕ, Robust.policyValue M u t = Robust.robustValue M t := by
  constructor
  · exact (RobustDP.robust_value_vs_policy_value M).2.1 u
  · intro hopt t i a
    have h1 := congrFun (hopt t.val) i
    rw [pv_lt M u t.val t.isLt, rv_lt M t.val t.isLt, hopt (t.val + 1)] at h1
    simp only [Fin.eta] at h1
    rw [h1]
    exact ciInf_le (Set.finite_range _).bddBelow a
