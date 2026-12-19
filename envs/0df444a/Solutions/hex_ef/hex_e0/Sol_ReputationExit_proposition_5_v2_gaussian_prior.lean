-- Prove2me | solution 1 for ReputationExit.proposition_5_v2_gaussian_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:48.48525+00:00
-- url     : https://prove2.me/submissions/07688f0e-33da-4f76-a5cf-57de12d5162c

import Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
import Theorems.hex_f3.hex_a7.Thm_ReputationExit_gaussian_prior_regular

set_option autoImplicit false

open MeasureTheory Set NNReal ProbabilityTheory ReputationExit

theorem solution (G : RegimeGame) (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hp : G.p = gaussianPDFReal m v)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  obtain ⟨hL, hd⟩ := ReputationExit.gaussian_prior_regular m v hv
  rw [← hp] at hL hd
  exact ReputationExit.proposition_5_v2_regular G hL (fun θ _ => hd θ) clo chi hclo hchi
