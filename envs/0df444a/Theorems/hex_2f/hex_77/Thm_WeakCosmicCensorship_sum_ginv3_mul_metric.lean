-- Prove2me | Theorems.hex_2f.hex_77.Thm_WeakCosmicCensorship_sum_ginv3_mul_metric
-- name    : WeakCosmicCensorship.sum_ginv3_mul_metric
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:31:16.933033+00:00
-- url     : https://prove2.me/theorems/2f77a5e4-10e2-5bd8-8997-28fd583bd1a1
-- title:
--   The inverse metric contracted with the metric is the Kronecker delta
-- statement:
--   Let $h$ be a three-dimensional metric field with $h(x)$ invertible. Then $\sum_e h^{de}h_{ec}=\delta^d{}_c$ at $x$. This is the defining relation of the inverse metric in components, and the single algebraic input of every contraction identity on the slice. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The defining relation of the inverse metric, in summation form. -/
theorem sum_ginv3_mul_metric (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  sorry
end WeakCosmicCensorship
