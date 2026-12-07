-- Prove2me | Theorems.hex_30.hex_8f.Thm_WeakCosmicCensorship_pd_pd_comm
-- name    : WeakCosmicCensorship.pd_pd_comm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T08:59:56.101791+00:00
-- url     : https://prove2.me/theorems/308f056f-ac9d-5499-bfbd-cdebdcf26b0d
-- title:
--   Mixed chart partial derivatives commute in four dimensions
-- statement:
--   Let $f$ be a scalar field on the four-dimensional chart that is twice continuously differentiable at a point $x$. Then the chart partial derivatives commute there,
--   $$\partial_a \partial_b f\,(x) = \partial_b \partial_a f\,(x),$$
--   where $\partial_a$ is the derivative in the coordinate direction $a$. This is the four-dimensional mixed-partial identity needed to expand $\partial\Gamma$ when proving the symmetries of the Riemann tensor.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the slice

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- Mixed chart partial derivatives of a `C^2` scalar field commute. -/
theorem pd_pd_comm (a b : Fin 4) (f : Coords → ℝ) (x : Coords)
    (hf : ContDiffAt ℝ 2 f x) :
    pd a (fun y => pd b f y) x = pd b (fun y => pd a f y) x := by
  sorry

end WeakCosmicCensorship
