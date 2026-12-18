-- Prove2me | Theorems.hex_0b.hex_9f.Thm_AutobidInapprox_theorem_3_19
-- name    : AutobidInapprox.theorem_3_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:53.510483+00:00
-- url     : https://prove2.me/theorems/0b9ff1c6-fc33-52a6-8061-3e7871f42596
-- title:
--   Theorem 3.19 — welfare inapproximability 2/(1+γ+ε) under γ-approximate signals
-- statement:
--   Let $\gamma\in[0,1)$. For every constant $\varepsilon>0$ there is $s>0$ such that it is NP-hard to distinguish instances carrying $\gamma$-approximate signals, used as reserve prices, that have an autobidding equilibrium with welfare at least $\max\big(1,\frac2{1+\gamma+\varepsilon}\big)s$ from those all of whose autobidding equilibria have welfare below $s$. Hence computing an autobidding equilibrium whose welfare approximates the welfare-optimal autobidding equilibrium within a factor $2/(1+\gamma+\varepsilon)$ is NP-hard.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: "under reserve prices set to γ-approximate signals" → the instance carries signals sig with γ·v ≤ sig ≤ v (Code.ValidSig γ); sig_ij is autobidder i's reserve price on item j: i can win j only if its bid is at least sig_ij and then pays max(sig_ij, highest competing bid); no item reserve prices; reason: the signals are part of the auctioneer's input (Definition 3.16); the paper's reductions choose them
--   - reading: approximation factor ρ (ρ ≥ 1 in (3), p. 9) → factor max(1, ρ); a factor ≤ 1 asks for the optimum itself; reason: an approximation factor below 1 is not meaningful; hardness at factor 1 follows from any larger gap
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 3.19, p. 18 (PDF 20); proof p. 31 (PDF 33)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 3.19** (arXiv:2602.09110v1, p. 18). Let `γ ∈ [0, 1)`. Under reserve prices set to
`γ`-approximate signals, for every constant `ε > 0` it is NP-hard to compute an autobidding
equilibrium whose welfare approximates the welfare-optimal one within a factor `2/(1 + γ + ε)`: the
gap problem with factor `max(1, 2/(1 + γ + ε))` on instances carrying `γ`-approximate signals is
NP-hard. -/
theorem theorem_3_19 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    EqApproxHard (Code.ValidSig γ) .welfare (fun _ => 2 / (1 + γ + ε)) := by sorry

end AutobidInapprox
