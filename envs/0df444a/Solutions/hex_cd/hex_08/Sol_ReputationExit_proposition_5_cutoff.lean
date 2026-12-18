-- Prove2me | solution 1 for ReputationExit.proposition_5_cutoff
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:38:09.10295+00:00
-- url     : https://prove2.me/submissions/256797c4-5855-4263-ac74-8bd9e5a64549
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7d.hex_f5.Thm_ReputationExit_gain_cost_strict
import Theorems.hex_1d.hex_86.Thm_ReputationExit_proposition_5_unique

set_option autoImplicit false

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn xstar (Set.Ioi 0) := by
  obtain ⟨ςt, hςt, h⟩ := proposition_5_unique G
  refine ⟨ςt, hςt, fun ς hς hA3 => ?_⟩
  obtain ⟨xstar, hx⟩ := h ς hς hA3
  refine ⟨xstar, fun c hc => ⟨(hx c hc).1, (hx c hc).2.1⟩, ?_⟩
  intro a ha b hb hab
  have hlt := gain_cost_strict G hς.1 hA3 (xstar a) (xstar a) hab
  have h0 : G.gain ς a (RegimeGame.cutoff (xstar a)).1 (xstar a) = 0 :=
    ((hx a ha).2.2.1 (xstar a)).2 rfl
  rcases lt_trichotomy (xstar b) (xstar a) with h | h | h
  · exact h
  · exfalso
    have hb0 : G.gain ς b (RegimeGame.cutoff (xstar b)).1 (xstar b) = 0 :=
      ((hx b hb).2.2.1 (xstar b)).2 rfl
    rw [h] at hb0
    linarith
  · exfalso
    have := (hx b hb).2.2.2 (xstar a) h
    linarith
