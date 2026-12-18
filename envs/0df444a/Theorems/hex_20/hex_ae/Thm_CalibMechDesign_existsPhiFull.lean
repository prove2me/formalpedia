-- Prove2me | Theorems.hex_20.hex_ae.Thm_CalibMechDesign_existsPhiFull
-- name    : CalibMechDesign.existsPhiFull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:02:15.2134+00:00
-- url     : https://prove2.me/theorems/20aeff90-e7d5-5984-a67f-d5c46e0d4583
-- title:
--   Existence of a statewise optimal direct mechanism
-- statement:
--   For finite agent, state, type and allocation spaces, let $w$ be the designer's payoff and let types be independent conditional on the state. There exists a measurable mechanism $\varphi$ such that for every state and device draw,
--   $$\varphi(\cdot,\omega,\varepsilon)\in\arg\max_{d\text{ IC and IR at }\omega}\mathbb E[w\mid\omega,d].$$
--
--   This gives the existence assertion in Theorem 1 even when agent utilities depend on the state.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Theorem 1 (p. 11), Appendix A proof (pp. 37–38).

import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

open CalibMechDesign Finset Set MeasureTheory

theorem CalibMechDesign.existsPhiFull {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) :
    ∃ φ, IsPhiFull M w φ := by sorry
