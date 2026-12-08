-- Prove2me | Theorems.hex_1a.hex_30.Thm_ChanTomoPT_theorem_3_5
-- name    : ChanTomoPT.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:58.787483+00:00
-- url     : https://prove2.me/theorems/1a30f315-0242-5b78-8445-20ea5db68ae8
-- title:
--   Theorem 3.5 — Heisenberg-scaling upper bounds at τ = 1 (Choi and diamond)
-- statement:
--   Suppose $\tau=rd_2/d_1=1$. There is a parallel tester making $O(rd_1d_2/\varepsilon)$ queries to an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ that outputs $\mathcal F$ with $\frac1{d_1}\|C_{\mathcal F}-C_{\mathcal E}\|_1\le\varepsilon$ with probability at least $2/3$; and one making $O(\min\{rd_1^{1.5}d_2/\varepsilon,rd_1d_2/\varepsilon^2\})$ queries that outputs $\mathcal F$ with $\|\mathcal F-\mathcal E\|_\diamond\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - reading: ‖(1/d)C_F − (1/d)C_E‖₁ → choiDist F E = ‖C_F − C_E‖₁ / d1; reason: d is the input dimension d1 (Definition 2.4)
--   - reading: range of ε not stated → ε ∈ (0, 1); reason: the range of Lemma 8.1 / the cited tomography algorithms the proof uses
--   - reading: an estimate F → estimates are channels in QChan^r_{d1,d2}; reason: the proof outputs Contract_r(W), a channel of Kraus rank ≤ r (estimation task A_E ⊆ QChan^r)
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.5, p. 20

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.5** (arXiv:2604.17369v2, Theorem 3.5, p. 20). Suppose `τ = r d2 / d1 = 1`. There is
a parallel tester making `O(r d1 d2 / ε)` queries to an unknown `E ∈ QChan^r_{d1,d2}` that produces
an estimate `F` with `‖(1/d1) C_F − (1/d1) C_E‖₁ ≤ ε` with probability at least `2/3`. Moreover,
there is a parallel tester making `O(min{r d1^{1.5} d2 / ε, r d1 d2 / ε²})` queries that produces
an estimate `F` with `‖F − E‖_⋄ ≤ ε` with probability at least `2/3`.

One absolute constant `C` for both clauses, chosen before `d1, d2, r, ε`; estimates are channels
in `QChan^r_{d1,d2}`; `ε ∈ (0, 1)`; the page's `1/d` is `1/d1`. -/
theorem theorem_3_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, 0 < d1 → 0 < d2 → 0 < r → r * d2 = d1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∃ n : ℕ, (n : ℝ) ≤ C * r * d1 * d2 / ε ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => choiDist F E) ε n) ∧
        (∃ n : ℕ, (n : ℝ) ≤ C * min (r * (d1 : ℝ) ^ (3 / 2 : ℝ) * d2 / ε) (r * d1 * d2 / ε ^ 2) ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => diamondDist F E) ε n) := by sorry

end ChanTomoPT
