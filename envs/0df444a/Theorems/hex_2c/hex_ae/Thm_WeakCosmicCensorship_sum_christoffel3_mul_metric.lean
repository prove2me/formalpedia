-- Prove2me | Theorems.hex_2c.hex_ae.Thm_WeakCosmicCensorship_sum_christoffel3_mul_metric
-- name    : WeakCosmicCensorship.sum_christoffel3_mul_metric
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:17:06.50751+00:00
-- url     : https://prove2.me/theorems/2cae9031-8955-5dfd-8efe-fa370e7e980d
-- title:
--   Christoffel symbol of the first kind
-- statement:
--   Raising the upper index of the three-dimensional Christoffel symbol with the metric gives the symmetrised half-sum of metric derivatives, the symbol of the first kind.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem sum_christoffel3_mul_metric (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  sorry
end WeakCosmicCensorship
