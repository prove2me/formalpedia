-- Prove2me | Theorems.hex_1e.hex_08.Thm_NodeStableProj_Main_proposition_3_7_of_countable
-- name    : NodeStableProj.Main.proposition_3_7_of_countable
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:05:07.585968+00:00
-- url     : https://prove2.me/theorems/1e08b362-4f56-5b47-b6b5-deb781f0f20a
-- title:
--   Proposition 3.7 for countably-valued measurable mechanisms — concurrent s-sparse composition
-- statement:
--   Let $\{M_j\}$ be interactive mechanisms with a countable output space $Y$ such that for every mechanism $j$, input list and output $y$ the set of private tapes on which $M_j$ answers $y$ is measurable. Suppose each $M_j$ is $(\tilde\varepsilon,0)$-differentially private in the continual-release model with adaptive inputs, and that the adversary $A$ and the identifier define a concurrent $s$-sparse parallel composition of the $M_j$. Then:
--
--   1. for all $(\varepsilon,\delta')$ valid for the noninteractive composition of $s$ mechanisms that are $(\tilde\varepsilon,0)$-differentially private, the output laws of $A$ with identifier bits $0$ and $1$ are $(\varepsilon,\delta')$-indistinguishable;
--   2. for every $\delta'>0$ they are $(\varepsilon,\delta')$-indistinguishable with $\varepsilon=\tilde\varepsilon\sqrt{2s\ln(1/\delta')}+s\tilde\varepsilon\,\dfrac{e^{\tilde\varepsilon}-1}{e^{\tilde\varepsilon}+1}$.
--
--   **Formalization Note.** Compared with the published statement `NodeStableProj.Main.proposition_3_7`, this one adds the hypotheses that $Y$ is countable and that the answers of each mechanism are measurable events of its tape. The paper's setting has these (its detectors answer with one bit), and the published form does not assume them.
-- source:
--   Proposition 3.7 of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), p. 16, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf, with countable outputs and measurable mechanisms

import Mathlib
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

open MeasureTheory

namespace NodeStableProj.Main

theorem proposition_3_7_of_countable {J X Y Z : Type} [DecidableEq J] [MeasurableSpace Z]
    [Countable Y] (M : J → Mechanism X Y) (A : Adversary J X Y Z) (s : ℕ) (εt : ℝ)
    (hM : ∀ (j : J) (xs : List X) (y : Y), MeasurableSet {ω | (M j).resp ω xs = y})
    (hDP : ∀ j, IsContinualDP (M j) εt) (hA : IsSparseComposition M A s) :
    (∀ ε δ' : ℝ, NonInteractiveComposition s εt ε δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true) ε δ') ∧
    (∀ δ' : ℝ, 0 < δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true)
        (εt * Real.sqrt (2 * s * Real.log (1 / δ')) +
          s * εt * (Real.exp εt - 1) / (Real.exp εt + 1)) δ') := by sorry

end NodeStableProj.Main
