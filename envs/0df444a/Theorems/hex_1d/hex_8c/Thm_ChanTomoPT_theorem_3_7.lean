-- Prove2me | Theorems.hex_1d.hex_8c.Thm_ChanTomoPT_theorem_3_7
-- name    : ChanTomoPT.theorem_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:37.796061+00:00
-- url     : https://prove2.me/theorems/1d8c6e68-6617-51bd-a9cf-89fe8f24c8fd
-- title:
--   Theorem 3.7 — O((r d2 − d1) d1/ε² + d1²/ε) queries for Choi tomography at τ > 1
-- statement:
--   Suppose $\tau>1$. There is a parallel tester making $O((rd_2-d_1)d_1/\varepsilon^2+d_1^2/\varepsilon)$ queries to an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ that outputs $\mathcal F$ with $\frac1{d_1}\|C_{\mathcal F}-C_{\mathcal E}\|_1\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - reading: ‖(1/d)C_F − (1/d)C_E‖₁ → choiDist F E = ‖C_F − C_E‖₁ / d1; reason: d is the input dimension d1 (Definition 2.4)
--   - reading: range of ε not stated → ε ∈ (0, 1); reason: the range of Lemma 8.1 / the cited tomography algorithms the proof uses
--   - reading: an estimate F → estimates are channels in QChan^r_{d1,d2}; reason: the proof outputs Contract_r(W), a channel of Kraus rank ≤ r (estimation task A_E ⊆ QChan^r)
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.7, p. 21

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.7** (arXiv:2604.17369v2, Theorem 3.7, p. 21). Suppose `τ = r d2 / d1 > 1`. There is
a parallel tester making `O((r d2 − d1) d1 / ε² + d1² / ε)` queries to an unknown
`E ∈ QChan^r_{d1,d2}` that produces an estimate `F` with `‖(1/d1) C_F − (1/d1) C_E‖₁ ≤ ε` with
probability at least `2/3`.

One absolute constant `C`, chosen before `d1, d2, r, ε`; estimates are channels in
`QChan^r_{d1,d2}`; `ε ∈ (0, 1)`; the page's `1/d` is `1/d1`. -/
theorem theorem_3_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, 0 < d1 → 0 < d2 → 0 < r → d1 < r * d2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ n : ℕ, (n : ℝ) ≤ C * ((((r * d2 : ℕ) : ℝ) - d1) * d1 / ε ^ 2 + (d1 : ℝ) ^ 2 / ε) ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => choiDist F E) ε n := by sorry

end ChanTomoPT
