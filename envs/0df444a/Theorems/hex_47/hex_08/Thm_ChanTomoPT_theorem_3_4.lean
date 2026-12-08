-- Prove2me | Theorems.hex_47.hex_08.Thm_ChanTomoPT_theorem_3_4
-- name    : ChanTomoPT.theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:46.874861+00:00
-- url     : https://prove2.me/theorems/4708ca4b-d1ae-568f-9a1c-a634527848d5
-- title:
--   Theorem 3.4 — O(r d1 d2/ε²) parallel queries suffice for diamond-norm channel tomography
-- statement:
--   There is a parallel tester making $O(rd_1d_2/\varepsilon^2)$ queries to an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ that outputs an estimate $\mathcal F$ with $\|\mathcal F-\mathcal E\|_\diamond\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - reading: range of ε not stated → ε ∈ (0, 1); reason: the range of Lemma 8.1 / the cited tomography algorithms the proof uses
--   - reading: an estimate F → estimates are channels in QChan^r_{d1,d2}; reason: the proof outputs Contract_r(W), a channel of Kraus rank ≤ r (estimation task A_E ⊆ QChan^r)
--   - reading: no explicit condition on r d2 versus d1 → d1 ≤ r d2; reason: the standing assumption τ = r d2/d1 ≥ 1 of Theorem 1.2 and p. 13 (QChan^r_{d1,d2} is empty otherwise)
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.4, p. 20

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.4** (arXiv:2604.17369v2, Theorem 3.4, p. 20). There is a parallel tester that makes
`O(r d1 d2 / ε²)` queries to an unknown channel `E ∈ QChan^r_{d1,d2}` and produces an estimate `F`
with `‖F − E‖_⋄ ≤ ε` with probability at least `2/3`.

`O(·)` is one absolute constant `C` chosen before `d1, d2, r, ε`; the estimates are channels in
`QChan^r_{d1,d2}` (the proof outputs `Contract_r(W)`); `ε ∈ (0, 1)` (the range of Lemma 8.1 used
by the proof); `r d2 ≥ d1` is the standing assumption under which the class is nonempty (p. 13). -/
theorem theorem_3_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, 0 < d1 → 0 < d2 → 0 < r → d1 ≤ r * d2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ n : ℕ, (n : ℝ) ≤ C * r * d1 * d2 / ε ^ 2 ∧
          ParTomography (QChan r d1 d2) (· ∈ QChan r d1 d2) (fun F E => diamondDist F E) ε n := by sorry

end ChanTomoPT
