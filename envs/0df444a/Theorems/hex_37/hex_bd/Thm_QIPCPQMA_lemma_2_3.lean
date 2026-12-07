-- Prove2me | Theorems.hex_37.hex_bd.Thm_QIPCPQMA_lemma_2_3
-- name    : QIPCPQMA.lemma_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:19.722501+00:00
-- url     : https://prove2.me/theorems/37bd8780-e987-50ae-affd-a86f3de28641
-- title:
--   Lemma 2.3 — amplified tester for a classical locally testable code
-- statement:
--   Let $C=\ker H$, $H\in\mathbb F_2^{m\times n}$, be locally testable with soundness $\rho>0$, every row of $H$ having weight at most $R$, and let $\kappa>\rho$.
--
--   1. For every number $N$ of sampled rows, the tester of Definition 2.2 with $N$ repetitions has query complexity at most $Q=NR$ and, for every $x\in\mathbb F_2^n$,
--   $$\Pr[\text{reject }x]\ \ge\ 1-\Big(1-\rho\,\frac{d_H(x,C)}{n}\Big)^{N}.$$
--   2. For every $\varepsilon\in(0,1)$, the same tester with $N=\big\lceil\frac{\kappa}{\rho}\cdot\frac{\log(1/\varepsilon)}{1-\varepsilon}\big\rceil$ repetitions (query complexity at most $NR$) satisfies, for every $x$,
--   $$\Pr[\text{reject }x]\ \ge\ \min\Big\{\kappa\,\frac{d_H(x,C)}{n},\ 1-\varepsilon\Big\}.$$
--
--   This amplification turns the soundness $\rho$ of a code into a rejection probability of order $\kappa\,d_H/n$, at the cost of $O(\kappa/\rho)$ queries; it is the tester $L_W$ of the validity checks (Lemma 8.8).
--
--   Differences from the source:
--   - encoding: query complexity Q with Q/R samples, and Q = R·(κ/ρ)·log(1/ε)/(1−ε) → N ∈ ℕ samples (every N in part 1; N = ⌈(κ/ρ)·log(1/ε)/(1−ε)⌉ in part 2) with query complexity at most N·R; reason: a tester samples a whole number of rows; the printed real values are boundary conventions, and the rejection bound is monotone in N
--   - generalization: there exists a code tester with these properties → the row-sampling tester of Definition 2.2 (the tester the proof builds) has these properties; reason: exhibiting the tester implies the existence statement
--   - reading: log (base unspecified) → natural logarithm Real.log; reason: the proof bounds 1 − (1 − y)^N by 1 − exp(−yN) and needs exp(−log(1/ε)) = ε
--   - encoding: soundness ρ and a small ε, left implicit → hypotheses 0 < ρ and 0 < ε < 1; reason: κ/ρ and log(1/ε)/(1−ε) are undefined otherwise; nondegeneracy conditions only
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 10, PDF 13, Lemma 2.3

import Definitions.hex_2b.hex_56.Def_QIPCPQMA_LTC

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 2.3 (p. 10, PDF 13). Let `C = ker H` (`H ∈ 𝔽₂^{m×n}`) be locally
testable with soundness `ρ > 0`, each row of `H` of weight at most `R`, and `κ > ρ`.
(1) For every number `N` of sampled rows, the row-sampling tester reads at most `Q = N·R` bits
and rejects every `x` with probability at least `1 − (1 − ρ d_H(x,C)/n)^N`.
(2) For every `ε ∈ (0,1)`, with `N = ⌈(κ/ρ)·log(1/ε)/(1 − ε)⌉` samples (query complexity at most
`N·R`) the tester rejects every `x` with probability at least `min{κ d_H(x,C)/n, 1 − ε}`. -/
theorem lemma_2_3 {m n R : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ κ : ℝ) (hρ : 0 < ρ)
    (hltc : IsLTC H ρ) (hR : ∀ i, hw (H i) ≤ R) (hκ : ρ < κ) :
    (∀ N : ℕ, (∀ s : Fin N → Fin m, (rowTesterQueries H s).card ≤ N * R) ∧
      ∀ x : F2Vec n, 1 - (1 - ρ * (distCode H x : ℝ) / n) ^ N ≤ rowTesterRejProb H N x) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ s : Fin (amplifiedSamples κ ρ ε) → Fin m,
          (rowTesterQueries H s).card ≤ amplifiedSamples κ ρ ε * R) ∧
      ∀ x : F2Vec n, min (κ * (distCode H x : ℝ) / n) (1 - ε) ≤
        rowTesterRejProb H (amplifiedSamples κ ρ ε) x) := by sorry

end QIPCPQMA
