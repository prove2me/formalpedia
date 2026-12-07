-- Prove2me | Theorems.hex_21.hex_25.Thm_WeakCosmicCensorship_sum_christoffel_mul_metric
-- name    : WeakCosmicCensorship.sum_christoffel_mul_metric
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T09:18:49.958765+00:00
-- url     : https://prove2.me/theorems/21257140-3197-595a-b002-6d2b0c9e3a64
-- title:
--   The metric-dual of the four-dimensional Christoffel symbol
-- statement:
--   For a metric that is symmetric at the point $x$ and invertible there, the Christoffel symbol of the second kind contracted with the metric is the symbol of the first kind:
--   $$\sum_e \Gamma^e{}_{ab}\, g_{ec} = \tfrac12\big(\partial_a g_{cb} + \partial_b g_{ac} - \partial_c g_{ab}\big).$$
--   This is the four-dimensional analogue of `sum_christoffel3_mul_metric`, and it is the identity that converts a derivative of the metric into Christoffel symbols in the $\partial\Gamma$ expansion of the Riemann tensor.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem sum_christoffel_mul_metric (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  sorry

end WeakCosmicCensorship
