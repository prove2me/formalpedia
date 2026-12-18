-- Prove2me | Theorems.hex_46.hex_49.Thm_AutobidInapprox_theorem_3_14
-- name    : AutobidInapprox.theorem_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:53.591745+00:00
-- url     : https://prove2.me/theorems/46497211-08e5-5609-8b6d-bf2afefb45a1
-- title:
--   Theorem 3.14 — (2 − ε)-inapproximability of the welfare-optimal equilibrium
-- statement:
--   For every constant $\varepsilon>0$ there is $s>0$ such that it is NP-hard to distinguish plain autobidding instances (rational data, at least one autobidder) having an autobidding equilibrium with welfare at least $\max(1,2-\varepsilon)\,s$ from those all of whose autobidding equilibria have welfare below $s$. Hence computing an autobidding equilibrium whose welfare is within a factor $2-\varepsilon$ of the welfare-optimal autobidding equilibrium is NP-hard. The comparison is with the best autobidding equilibrium, not with the optimal allocation.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: approximation factor ρ (ρ ≥ 1 in (3), p. 9) → factor max(1, ρ); a factor ≤ 1 asks for the optimum itself; reason: an approximation factor below 1 is not meaningful; hardness at factor 1 follows from any larger gap
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 3.14, p. 17 (PDF 19); argument pp. 16-17 (PDF 18-19)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 3.14** (arXiv:2602.09110v1, p. 17). For every constant `ε > 0`, it is NP-hard to compute
an autobidding equilibrium whose welfare approximates the welfare-optimal autobidding equilibrium
within a factor `2 − ε`: there is a threshold `s > 0` such that it is NP-hard to distinguish plain
instances having an autobidding equilibrium with welfare at least `max(1, 2 − ε)·s` from plain
instances all of whose autobidding equilibria have welfare below `s`. -/
theorem theorem_3_14 (ε : ℝ) (hε : 0 < ε) :
    EqApproxHard Code.Valid .welfare (fun _ => 2 - ε) := by sorry

end AutobidInapprox
