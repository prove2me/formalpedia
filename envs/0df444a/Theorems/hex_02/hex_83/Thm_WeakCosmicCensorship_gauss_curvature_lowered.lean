-- Prove2me | Theorems.hex_02.hex_83.Thm_WeakCosmicCensorship_gauss_curvature_lowered
-- name    : WeakCosmicCensorship.gauss_curvature_lowered
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-05T23:58:14.923748+00:00
-- url     : https://prove2.me/theorems/0283a848-54cf-592a-89e6-37e8c7b29bab
-- title:
--   The Gauss equation for a hypersurface, with both sides lowered
-- statement:
--   Let $g$ be a Lorentzian metric on $U$, $\iota:\mathbb{R}^3\to U$ a $C^2$ immersion of a hypersurface with unit timelike normal $n$ orthogonal to the slice, and let $h_{ab}=g_{AB}\partial_a\iota^A\partial_b\iota^B$, $k_{ab}=-g_{AB}(\partial_a\partial_b\iota^A+\Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D)n^B$.
--
--   **Conclusion:** for all $a,b,c,d$,
--   $$\sum_{ABCD} R_{ABCD}\,\partial_a\iota^A\partial_b\iota^B\partial_c\iota^C\partial_d\iota^D
--    = h_{ae}\,{}^3R^e{}_{bcd} + k_{ac}k_{bd} - k_{ad}k_{bc},$$
--   where $R_{ABCD}$ is the ambient Riemann tensor **lowered** with $g$, and ${}^3R^e{}_{bcd}$ is the Riemann tensor of $h$ with its first index up, contracted with $h_{ae}$ — so the intrinsic term is the fully lowered three-dimensional curvature. Both sides are then $(0,4)$ tensors on the slice, which is what makes the double contraction with $h^{ac}h^{bd}$ give $^3R + (\operatorname{tr}_h k)^2 - k_{ab}k^{ab}$.
--
--   **Index note.** With the first index of ${}^3R$ left up, the identity is false: on a tilted slice of Schwarzschild at $r=3M$ the lowered ambient side and the lowered intrinsic side plus the quadratic term agree exactly ($4.765503$), while the version with the upper three-dimensional index gives $0.555975$ instead.
-- source:
--   Wald, General Relativity (1984), ch. 10; Poisson, A Relativist's Toolkit, ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem gauss_curvature_lowered (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by sorry
end WeakCosmicCensorship
