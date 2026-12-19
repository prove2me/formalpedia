-- Prove2me | Theorems.hex_1a.hex_51.Thm_AutobidInapprox_signal_poa_capped_surplus
-- name    : AutobidInapprox.signal_poa_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:49:25.000678+00:00
-- url     : https://prove2.me/theorems/1a5103f7-97ce-55fe-9c4c-cd1a8a639dca
-- title:
--   Signals: $\mathrm{OPT}+\sum_{m_i=M}\mathrm{sur}_i\le(2-\gamma)\,\mathrm{Wel}$
-- statement:
--   This result refines the $2-\gamma$ price-of-anarchy bound under reserve prices set to $\gamma$-approximate signals (Definition 3.16). That bound is due to Balseiro et al. (2021) and is recalled on p. 18 of the source.
--
--   Consider an instance with nonnegative values $v_{ij}\ge0$, multiplier cap $M$, and signals satisfying $\gamma v_{ij}\le\mathrm{sig}_{ij}\le v_{ij}$ with $\gamma\le1$, used as reserve prices. Let $(m,x)$ be an autobidding equilibrium in which every item is fully allocated, and let $p_{ij}$ be the price paid by $i$ on item $j$: the larger of the highest competing bid and the reserve faced by $i$. Write $\mathrm{sur}_i=\sum_jx_{ij}(v_{ij}-p_{ij})\ge0$ for the surplus of autobidder $i$. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)+\sum_{i:\,m_i=M}\mathrm{sur}_i\;\le\;(2-\gamma)\,\mathrm{Wel}(x).
--   $$
--
--   Thus the $2-\gamma$ bound can only be approached by equilibria in which the autobidders at the cap extract almost no surplus. For $\gamma=0$ this recovers the capped-surplus refinement of Proposition 2.6, here with reserve prices allowed.
--
--   **Formalization Note** The signals are `GammaSignals γ`, and the reserve faced by $i$ is the maximum of the item reserve and $\mathrm{sig}_{ij}$. Full allocation is assumed explicitly, as in the platform's `signal_poa`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 (p. 17), the 2-γ PoA bound of Balseiro et al. recalled on p. 18, and Definition 2.1 Item 5 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Capped-surplus refinement of the `2 - γ` bound under approximate signals** (Definition 3.16,
p. 17, and the `2 - γ` price-of-anarchy bound discussed on p. 18 of arXiv:2602.09110v1, with
Definition 2.1 Item 5, p. 8). Let the reserve prices be `γ`-approximate signals with `γ ≤ 1`, and let
`(m, x)` be an autobidding equilibrium in which every item is fully allocated. Writing
`p_{ij}` for the price paid by `i` on item `j`, the optimal welfare plus the total surplus
`Σ_j x_{ij} (v_{ij} - p_{ij})` of the autobidders at the cap `m_i = M` is at most `(2 - γ) Wel(x)`. -/
theorem signal_poa_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare +
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 - γ) * I.welfare x := by
  sorry
end AutobidInapprox
