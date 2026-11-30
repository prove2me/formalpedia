-- Prove2me | Theorems.hex_2e.hex_59.Thm_RobustOpt2009_RobustMDP_RobustDP_weather_box_worst_case
-- name    : RobustOpt2009.RobustMDP.RobustDP.weather_box_worst_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:38.427532+00:00
-- url     : https://prove2.me/theorems/2e595150-203b-5a6f-ad07-459daf95724b
-- title:
--   Flight example: nature's worst-case weather probabilities $p_{g2g}=0.825$, $p_{b2b}=0.975$
-- statement:
--   In the flight example of Section 13.3, when bad weather is at least as costly as good weather, nature's worst-case choice inside the uncertainty box makes good weather as unlikely as possible. It sets
--
--   $$
--   p_{g2g}=p^n_{g2g}-\delta_g,\qquad p_{b2b}=p^n_{b2b}+\delta_b .
--   $$
--
--   With the book's numbers, these are $0.825$ and $0.975$.
--
--   The weather has states $g$ (index 0) and $b$ (index 1). The rows of its transition matrix range over the uncertainty box
--
--   $$
--   U_g=\{(p_{g2g},1-p_{g2g}):|p_{g2g}-p^n_{g2g}|\le\delta_g\},\qquad U_b=\{(1-p_{b2b},p_{b2b}):|p_{b2b}-p^n_{b2b}|\le\delta_b\},
--   $$
--
--   where $0\le\delta_g\le\min[p^n_{g2g},1-p^n_{g2g}]$ and $0\le\delta_b\le\min[p^n_{b2b},1-p^n_{b2b}]$. Let $v=(v_g,v_b)$ be a continuation value with $v_g\le v_b$, so bad weather is at least as costly. Then:
--
--   1. the row $(p^n_{g2g}-\delta_g,\ 1-p^n_{g2g}+\delta_g)$ lies in $U_g$ and maximizes $p\mapsto p_gv_g+p_bv_b$ over $U_g$;
--   2. the row $(1-p^n_{b2b}-\delta_b,\ p^n_{b2b}+\delta_b)$ lies in $U_b$ and maximizes the same function over $U_b$;
--   3. for the numerical data $p^n_{g2g}=p^n_{b2b}=0.9$ and $\delta_g=\delta_b=0.075$, these are $p_{g2g}=0.825$ and $p_{b2b}=0.975$, the "aggressive nature" probabilities used in the book's simulations.
--
--   These are the inner maximizers of the robust Bellman recursion (13.3.1) in the flight example, whenever the next-stage value is larger under bad weather.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Example 13.1.1 continued: uncertainty box U for [p_g2g; p_b2b], pp. 352-353; numerical results, 'nature does it best ... p_g2g = 0.825, p_b2b = 0.975', pp. 353-354. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem weather_box_worst_case (png pnb δg δb : ℝ) (hδg0 : 0 ≤ δg) (hδg1 : δg ≤ png)
    (hδg2 : δg ≤ 1 - png) (hδb0 : 0 ≤ δb) (hδb1 : δb ≤ pnb) (hδb2 : δb ≤ 1 - pnb)
    (v : Fin 2 → ℝ) (hv : v 0 ≤ v 1) :
    let Ug : Set (Fin 2 → ℝ) := {p | |p 0 - png| ≤ δg ∧ p 1 = 1 - p 0}
    let Ub : Set (Fin 2 → ℝ) := {p | |p 1 - pnb| ≤ δb ∧ p 0 = 1 - p 1}
    (![png - δg, 1 - (png - δg)] ∈ Ug ∧
      IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' Ug)
        ((png - δg) * v 0 + (1 - (png - δg)) * v 1)) ∧
    (![1 - (pnb + δb), pnb + δb] ∈ Ub ∧
      IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' Ub)
        ((1 - (pnb + δb)) * v 0 + (pnb + δb) * v 1)) ∧
    ((png = 0.9 ∧ pnb = 0.9 ∧ δg = 0.075 ∧ δb = 0.075) →
      png - δg = 0.825 ∧ pnb + δb = 0.975) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
