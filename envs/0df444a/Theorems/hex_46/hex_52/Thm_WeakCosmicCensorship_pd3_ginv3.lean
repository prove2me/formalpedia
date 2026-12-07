-- Prove2me | Theorems.hex_46.hex_52.Thm_WeakCosmicCensorship_pd3_ginv3
-- name    : WeakCosmicCensorship.pd3_ginv3
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T08:53:44.856039+00:00
-- url     : https://prove2.me/theorems/4652d5ed-9dd7-57ca-8e9a-6b76eb3db850
-- title:
--   The chart derivative of the inverse slice metric
-- statement:
--   Let $h$ be a metric field on the slice whose entries are differentiable at a point $x$ where $\det h(x) \neq 0$. Then the chart derivative of a component of the inverse metric is
--   $$\partial_a (h^{-1})^{ib} = -\sum_{j,k} (h^{-1})^{ik}\,(\partial_a h_{kj})\,(h^{-1})^{jb},$$
--   the classical formula $\partial g^{-1} = -g^{-1}(\partial g)g^{-1}$ in components.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; E. Poisson, A Relativist's Toolkit (2004), Section 3.1

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The chart derivative of the inverse slice metric: differentiating `h⁻¹ h = 1` gives
`∂_a (h⁻¹)^{ib} = -∑_{j,k} (h⁻¹)^{ik} (∂_a h_{kj}) (h⁻¹)^{jb}`. -/
theorem pd3_ginv3 (h : Field3) (x : Coords3)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  sorry

end WeakCosmicCensorship
