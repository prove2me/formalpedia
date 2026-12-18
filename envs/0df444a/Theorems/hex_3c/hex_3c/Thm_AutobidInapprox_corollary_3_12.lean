-- Prove2me | Theorems.hex_3c.hex_3c.Thm_AutobidInapprox_corollary_3_12
-- name    : AutobidInapprox.corollary_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:46.87531+00:00
-- url     : https://prove2.me/theorems/3c3c451b-0f2f-5d39-89ee-7f2a703eab3b
-- title:
--   Corollary 3.12 — polynomial inapproximability of revenue under the projection games conjecture
-- statement:
--   Assume the projection games conjecture (Conjecture 3.5, as formalized in `PGC`). Then there are a constant $c>0$ and a threshold $s>0$ such that, with $\rho=\max\big(1,(nk)^c\big)$, it is NP-hard to distinguish plain instances having an autobidding equilibrium with revenue at least $\rho s$ from those all of whose autobidding equilibria have revenue below $s$. Hence approximating the revenue-optimal autobidding equilibrium within a factor $(nk)^{\Omega(1)}$ is NP-hard.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: factor (nk)^{Ω(1)} → factor max(1, (nk)^c) for one exponent c > 0 fixed before the instances; reason: Ω(1) in the exponent is a positive constant
--   - generalization: Conjecture 3.5 for every soundness δ ≥ 1/N^c → the hypothesis requires only δ = (|w|+1)^{-a} for 0 < a ≤ c, with the bound on δ in terms of the input size; reason: a weaker hypothesis gives a stronger corollary; the proof uses only a polynomially small δ (δ = 1/|E|^c, p. 16), and every such δ is admitted by the printed conjecture
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 3.12, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems
import Definitions.hex_f5.hex_59.Def_AutobidInapprox_PGC

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 3.12** (arXiv:2602.09110v1, p. 16). Under the projection games conjecture
(Conjecture 3.5), computing an autobidding equilibrium that approximates the revenue-optimal one
within some polynomial factor `(nk)^{Ω(1)}` is NP-hard: there is an exponent `c > 0` such that, with
`n` autobidders, `k` items and the factor `max(1, (nk)^c)`, the revenue gap problem is NP-hard. -/
theorem corollary_3_12 (hPGC : ProjectionGamesConjecture) :
    ∃ c : ℝ, 0 < c ∧
      EqApproxHard Code.Valid .revenue (fun code => ((code.n : ℝ) * code.k) ^ c) := by sorry

end AutobidInapprox
