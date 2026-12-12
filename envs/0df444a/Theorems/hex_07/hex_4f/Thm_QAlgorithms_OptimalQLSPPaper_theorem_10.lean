-- Prove2me | Theorems.hex_07.hex_4f.Thm_QAlgorithms_OptimalQLSPPaper_theorem_10
-- name    : QAlgorithms.OptimalQLSPPaper.theorem_10
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:28.992137+00:00
-- url     : https://prove2.me/theorems/074fae32-62b3-5862-8fd3-17b538c86020
-- title:
--   Theorem 10 — lower bound $\Omega(\kappa\sqrt d\log(1/\epsilon))$
-- statement:
--   There are $c>0$ and thresholds $\kappa_0,d_0,\epsilon_0$ such that the frozen QLSP query complexity is at least $c\kappa\sqrt d\log(1/\epsilon)$ for $\kappa\ge\kappa_0$, $d\ge d_0$, $\epsilon\le\epsilon_0$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Theorem 10, §3.5.
--
--   **Differences from the source.** This is exactly the lower half of the mission goal.
--
--   **Proof uses.** Lemma 11, Lemma 12, Lemma 13.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem theorem_10 :
    ∃ c : ℝ, 0 < c ∧
      ∃ kappa0 : ℝ, 1 ≤ kappa0 ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧
      ∃ eps0 : ℝ, 0 < eps0 ∧ eps0 < 1 ∧
      ∀ kappa : ℝ, ∀ hkappa : 1 ≤ kappa, kappa0 ≤ kappa →
      ∀ d : ℕ, ∀ hd : 1 ≤ d, d0 ≤ d →
      ∀ eps : ℝ, ∀ heps : 0 < eps ∧ eps < 1, eps ≤ eps0 →
        ENNReal.ofReal (c * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps)) ≤
          OptimalQLSP.queryComplexity d hd kappa eps hkappa heps := by
  sorry

end QAlgorithms.OptimalQLSPPaper
