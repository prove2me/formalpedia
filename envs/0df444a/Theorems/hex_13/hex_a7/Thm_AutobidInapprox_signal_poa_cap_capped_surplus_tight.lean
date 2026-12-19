-- Prove2me | Theorems.hex_13.hex_a7.Thm_AutobidInapprox_signal_poa_cap_capped_surplus_tight
-- name    : AutobidInapprox.signal_poa_cap_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:26:08.34168+00:00
-- url     : https://prove2.me/theorems/13a704e3-3f73-5508-acfb-b849724a4924
-- title:
--   Tightness: $(M-\gamma)\mathrm{OPT}+(M-1)\,\mathrm{cs}\le(2M-1-\gamma M)\mathrm{Wel}$
-- statement:
--   This result shows that the capped-surplus price-of-anarchy bound under approximate-signal reserves and multiplier cap $M$ is tight.
--
--   That bound states: at a fully allocated autobidding equilibrium with $\gamma$-signal reserves,
--
--   $$
--   (M-\gamma)\,\mathrm{OPT}+(M-1)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})\le(2M-1-\gamma M)\,\mathrm{Wel}(x).
--   $$
--
--   **Claim.** For every $M\ge1$ and $\gamma\in[0,1)$ there is a valid instance with the following properties.
--
--   1. It has two autobidders and two items, multiplier cap $M$, and no item reserve prices.
--   2. Its reserve prices are $\gamma$-approximate signals ($\gamma v_{ij}\le s_{ij}\le v_{ij}$).
--   3. It has a fully allocated autobidding equilibrium $(m,x)$ with $\mathrm{Wel}(x)=M-\gamma$, while $\mathrm{OPT}=2M-1-\gamma M$.
--   4. The capped autobidders keep zero surplus.
--
--   Consequently the bound above holds with equality. In particular, neither the capped-surplus term nor the factor $\frac{2M-1-\gamma M}{M-\gamma}$ can be improved.
--
--   In the witness, autobidder 1 has values $(1-\gamma,\,M-1)$ and multiplier $M$, and wins both items. Its payments $M(1-\gamma)$ and $\gamma(M-1)$ sum exactly to its value $M-\gamma$. Autobidder 2 has values $(M(1-\gamma),\,0)$ and wins nothing.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the 2 - gamma price-of-anarchy discussion (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus bound under γ-signal reserves and cap `M` is tight** (Definition 3.16,
p. 17, and the `2 − γ` price-of-anarchy discussion on p. 18 of arXiv:2602.09110v1, with the
multiplier cap and maximal pacing of Definition 2.1, Items 4-5, p. 8). For every `M ≥ 1` and
`γ ∈ [0, 1)` there is an instance with two autobidders and two items, cap `M`, no item reserve prices
and γ-approximate signals as reserve prices, with a fully allocated autobidding equilibrium of
welfare `M − γ`, optimal welfare `2M − 1 − γM`, and zero surplus for the capped autobidders, so that
`(M − γ) · OPT + (M − 1) Σ_{m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij}) = (2M − 1 − γM) · Wel(x)`. -/
theorem signal_poa_cap_capped_surplus_tight (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = M - γ ∧
      I.optAllocWelfare = 2 * M - 1 - γ * M ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (I.M - γ) * I.optAllocWelfare +
          (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) =
        (2 * I.M - 1 - γ * I.M) * I.welfare x := by
  sorry

end AutobidInapprox
