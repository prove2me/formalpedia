-- Prove2me | Theorems.hex_02.hex_1a.Thm_CarbonPricingTraffic_example_4_2_market_prices
-- name    : CarbonPricingTraffic.example_4_2_market_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:25.644252+00:00
-- url     : https://prove2.me/theorems/021ad795-7a70-5183-b03c-b20377b4a9b0
-- title:
--   Example 4.2: the market equilibrium prices for every budget
-- statement:
--   Consider the network of Example 4.2: one commodity with demand $D>0$ and two parallel edges, where edge $e_1$ has travel time $\tau_{e_1}\equiv1$ and externality $g_{e_1}=0$, and edge $e_2$ has travel time $\tau_{e_2}\equiv0$ and externality $g_{e_2}=1$. Then $G(x)=x_{e_2}$. A price $\lambda\ge0$ is a *market equilibrium price* for the budget $B\ge0$ if some $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le B$ and $\lambda(G(x)-B)=0$ (Section 5.3). The set $\Lambda^{\mathrm{ME}}(B)$ of market equilibrium prices is:
--
--   1. $\Lambda^{\mathrm{ME}}(0)=[1,\infty)$;
--   2. $\Lambda^{\mathrm{ME}}(B)=\{1\}$ for $0<B<D$;
--   3. $\Lambda^{\mathrm{ME}}(D)=[0,1]$;
--   4. $\Lambda^{\mathrm{ME}}(B)=\{0\}$ for $B>D$.
--
--   The example shows every case of Lemma 5.6. The market equilibrium prices always form a closed interval $[\underline\lambda,\overline\lambda]$, which is unbounded exactly at the minimal budget $B_{\min}=0$, and degenerates to a point or a nontrivial interval otherwise. The equilibrium flow at the price $\lambda=1$ is not unique; this is the phenomenon Example 4.2 was introduced for.
--
--   **Formalization Note.** Paths are `Fin 2` (path `0` is $e_1$, path `1` is $e_2$); market equilibrium prices are `IsMarketEqPrice`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.2 (p. 25) combined with the market equilibrium prices of Section 5.3 and Lemma 5.6 (pp. 33-34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Example 4.2: the market equilibrium prices** (Example 4.2, p. 25, with the market equilibrium
prices of Section 5.3 and Lemma 5.6, pp. 33–34, of Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2). Two parallel edges with demand `D > 0`:
edge `e₁` has travel time `1` and externality `0`, edge `e₂` travel time `0` and externality `1`.
For a budget `B ≥ 0`, the set of market equilibrium prices is
`[1, ∞)` if `B = 0`, `{1}` if `0 < B < D`, `[0, 1]` if `B = D`, and `{0}` if `B > D`. -/
theorem example_4_2_market_prices (D : ℝ) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    (B = 0 → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = Set.Ici 1) ∧
    (0 < B → B < D → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = {1}) ∧
    (B = D → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = Set.Icc 0 1) ∧
    (D < B → {t : ℝ | N.IsMarketEqPrice τ g0 B t} = {0}) := by sorry

end CarbonPricingTraffic
