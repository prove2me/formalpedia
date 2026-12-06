-- Prove2me | Theorems.hex_00.hex_35.Thm_WeakCosmicCensorship_scalar_contraction_lowered3
-- name    : WeakCosmicCensorship.scalar_contraction_lowered3
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:26:42.962513+00:00
-- url     : https://prove2.me/theorems/003512fb-736d-5006-be93-beaa072d3285
-- title:
--   The double contraction of the lowered spatial Riemann tensor is the scalar curvature
-- statement:
--   Let $h$ be a symmetric three-dimensional metric field with $h(x)$ invertible. Let ${}^3R^a{}_{bcd}$ be the chart Riemann tensor of $h$, $\mathrm{Ric}_{bd}=\sum_a {}^3R^a{}_{bad}$ and ${}^3R=\sum_{bd}h^{bd}\mathrm{Ric}_{bd}$.
--
--   **Conclusion:** $\sum_{abcd} h^{ac}h^{bd}\big(\sum_e h_{ae}{}^3R^e{}_{bcd}\big) = {}^3R$.
--
--   The bracket is the fully lowered Riemann tensor, so both sides are scalars. The identity is a delta-contraction: $\sum_a h^{ac}h_{ae}=\delta^c{}_e$ reduces the left side to $\sum_{bcd}h^{bd}{}^3R^c{}_{bcd}$, the trace of the Ricci tensor after renaming. It needs no pair exchange; the only input is the inverse-metric relation.
--
--   **Evidence at publication:** verified symbolically at $x=(1/2,1/3,1/4)$ for the symmetric metric field $h$ with entries $1+x_0^2$, $x_0x_1$, $x_0x_1$, $1+x_1^2+x_2^2$, $x_2$, $1+x_2^2$.
-- source:
--   Wald, General Relativity (1984) ch. 3, 10; Poisson, A Relativist's Toolkit, ch. 3; Gourgoulhon, 3+1 Formalism (2012)

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The double contraction of the lowered three-dimensional Riemann tensor with the inverse metric
is the scalar curvature. -/
theorem scalar_contraction_lowered3 (h : Field3) (x : Coords3)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x))
      = scalarCurvature3 h x := by
  sorry
end WeakCosmicCensorship
