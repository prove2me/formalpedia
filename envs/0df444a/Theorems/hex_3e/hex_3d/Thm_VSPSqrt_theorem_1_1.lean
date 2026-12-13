-- Prove2me | Theorems.hex_3e.hex_3d.Thm_VSPSqrt_theorem_1_1
-- name    : VSPSqrt.theorem_1_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:44:47.077334+00:00
-- url     : https://prove2.me/theorems/3e3d5c0d-7f58-53e4-add2-e8ade3c6724a
-- title:
--   Theorem 1.1 — $R_{1/3}(\mathrm{VSP}_n)=\Theta(\sqrt n)$
-- statement:
--   There are absolute constants $c,C>0$ such that for every even $n\ge2$,
--   $$c\sqrt n\;\le\;R_{1/3}(\mathrm{VSP}_n)\;\le\;C\sqrt n .$$
--   Here $R_{1/3}(\mathrm{VSP}_n)$ is the least worst-case communication of a public-coin protocol with jointly measurable messages. On every input with $|x|=1$, $\dim H=n/2$, and $x\in H$ or $x\in H^\perp$, the protocol must decide which alternative holds with error probability at most $1/3$.
--
--   This is the paper's main theorem. The lower bound is the new result and the upper bound is Raz's protocol. Together they show that simulating one $\lceil\log_2n\rceil$-qubit message costs $\Theta(\sqrt n)$ classical bits, even with interaction.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 1.2, Theorem 1.1, p. 3 (lower bound proved in Section 3.4, p. 11; upper bound by Raz 1999, Theorem 3.8)

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem theorem_1_1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, Even n → 2 ≤ n →
      c * Real.sqrt n ≤ (R13 n : ℝ) ∧ (R13 n : ℝ) ≤ C * Real.sqrt n := by sorry
end VSPSqrt
