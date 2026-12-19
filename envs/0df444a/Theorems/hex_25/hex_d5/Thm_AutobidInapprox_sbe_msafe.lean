-- Prove2me | Theorems.hex_25.hex_d5.Thm_AutobidInapprox_sbe_msafe
-- name    : AutobidInapprox.sbe_msafe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:59:52.492847+00:00
-- url     : https://prove2.me/theorems/25d57409-dbf4-5c2b-8993-36ed99e1821b
-- title:
--   Safe multipliers $(1-\mu)/\varepsilon$ and $0$ in the price-of-anarchy instance
-- statement:
--   Fix $0<\varepsilon<1$ and consider the instance with two autobidders and two items, values
--
--   $$
--   v_{0\cdot}=(1,\varepsilon),\qquad v_{1\cdot}=(0,1),\qquad M=\frac2\varepsilon,
--   $$
--
--   and no reserve prices. This is the instance on which every autobidding equilibrium has welfare $1+\varepsilon$ while exact-RoS second-price sequences reach $\mathrm{OPT}=2$. For every $\mu\in\mathbb R$ the safe multipliers of Definition 4.7 are
--
--   $$
--   m_{\mathrm{safe},0}=\frac{1-\mu}{\varepsilon},\qquad m_{\mathrm{safe},1}=0 .
--   $$
--
--   Indeed, an interval $[1,m_0]$ with $m_0\ge1$ is pacing dominated for autobidder $0$ (Definition 4.6) exactly when $m_0<1/\varepsilon$: below $1/\varepsilon$ autobidder $0$ cannot outbid autobidder $1$ on item $1$, and it wins item $0$ anyway. No interval is pacing dominated for autobidder $1$.
--
--   Consequently, if $\mu<1-\varepsilon$, then $m_{\mathrm{safe},0}>1$, and no $(\alpha,\beta,\mu)$-approximate responsive learning sequence ever lets autobidder $0$ use multiplier $1$. In particular, the welfare-optimal uniform-bidding sequence is excluded, which is how responsiveness rules out the sequences that beat every equilibrium on this instance.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definitions 4.6-4.7 (pp. 20-21), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multipliers in the price-of-anarchy instance** (Definitions 4.6-4.7, arXiv:2602.09110v1,
pp. 20-21). For `0 < ε < 1` consider two autobidders and two items with values `(1, ε)` and `(0, 1)`,
cap `M = 2/ε` and no reserve prices. For every `μ`, the safe multipliers are
`m_{safe,0} = (1 − μ)/ε` and `m_{safe,1} = 0`. Consequently, if `μ < 1 − ε`, no
`(α, β, μ)`-approximate responsive learning sequence lets autobidder `0` use multiplier `1` in any
round `t ∈ [T]`. -/
theorem sbe_msafe (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.msafe μ 0 = (1 - μ) / ε ∧ I.msafe μ 1 = 0 ∧
      (μ < 1 - ε → ∀ (T : ℕ) (α β : ℝ) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
        I.IsResponsive T α β μ m x → ∀ t ∈ Finset.Icc 1 T, m t 0 ≠ 1) := by
  sorry

end AutobidInapprox
