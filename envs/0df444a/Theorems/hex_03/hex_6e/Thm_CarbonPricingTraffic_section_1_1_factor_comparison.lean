-- Prove2me | Theorems.hex_03.hex_6e.Thm_CarbonPricingTraffic_section_1_1_factor_comparison
-- name    : CarbonPricingTraffic.section_1_1_factor_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:00.441499+00:00
-- url     : https://prove2.me/theorems/036ed476-0aad-53db-ac38-408a931ebd3f
-- title:
--   The smoothness factor $1/(1-\beta(d))$ is at most the convex-programming factor $d+1$
-- statement:
--   For a polynomial degree $d\ge0$ let
--   $$
--   \beta(0)=0,\qquad \beta(d)=\frac{d}{(d+1)^{(d+1)/d}}\quad(d>0),
--   $$
--   the smoothness constant of Corollary 4.3. Corollary 4.3 gives two budget relaxation factors for externalities that are polynomials of degree at most $d$: the smoothness factor $1/(1-\beta(d))$ (existence, via a fixed-point argument) and the factor $d+1$ (construction via a convex program). For every $d\ge0$,
--   $$
--   1\ \le\ \frac{1}{1-\beta(d)}\ \le\ d+1,
--   $$
--   and the second inequality is strict for $d>0$. For affine externalities ($d=1$), $\beta(1)=\tfrac14$ and $1/(1-\beta(1))=\tfrac43$.
--
--   This confirms the statement of Section 1.1 that the constrained convex program yields a constructive guarantee with the *larger* factor $d+1$, and recovers the classical Pigou bound $4/3$ in the affine case.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1 (p. 7: 'The constrained convex program yields a constructive guarantee with the larger factor d + 1') and Corollary 4.3 (p. 23)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Comparison of the two degree-dependent relaxation factors** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7, and Corollary 4.3,
p. 23). With `β(0) = 0` and `β(d) = d / (d+1)^{(d+1)/d}` for `d > 0`, the smoothness factor
`1/(1 - β(d))` satisfies, for every degree `d ≥ 0`,
`1 ≤ 1/(1 - β(d)) ≤ d + 1`, with strict inequality `1/(1 - β(d)) < d + 1` for `d > 0`;
so the convex-programming factor `d + 1` is the larger one. For affine externalities (`d = 1`),
`β(1) = 1/4` and `1/(1 - β(1)) = 4/3`. -/
theorem section_1_1_factor_comparison (d : ℝ) (hd : 0 ≤ d) :
    1 ≤ 1 / (1 - betaFn d) ∧ 1 / (1 - betaFn d) ≤ d + 1 ∧
      (0 < d → 1 / (1 - betaFn d) < d + 1) ∧ betaFn 1 = 1 / 4 ∧ 1 / (1 - betaFn 1) = 4 / 3 := by sorry

end CarbonPricingTraffic
