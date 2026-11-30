-- Prove2me | Theorems.hex_40.hex_0b.Thm_NoHair_regular_static_vacuum_positive_end_zero_mass
-- name    : NoHair.regular_static_vacuum_positive_end_zero_mass
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-23T07:37:54.276378+00:00
-- url     : https://prove2.me/theorems/400b8357-3b70-4260-835c-3ec773bf5327
-- title:
--   Zero ADM mass of the positive half of the static double
-- statement:
--   For the regular static vacuum slice, put $h_+=((1+N)/2)^4h$ on its physical side. The ADM surface flux of $h_+$ tends to zero. The statement computes the mass of the actual rescaled metric in the original asymptotic chart.
-- source:
--   P. T. Chruściel, The classification of static vacuum space-times containing an asymptotically flat spacelike hypersurface with compact interior, Class. Quantum Grav. 16 (1999) 661–687, section 2, equations (2.1)–(2.4), and proof of Theorem 1.1 in section 5, equations (5.4)–(5.6), https://homepage.univie.ac.at/piotr.chrusciel/papers/chrusciel/static.pdf. G. L. Bunting and A. K. M. Masood-ul-Alam, Nonexistence of Multiple Black Holes in Asymptotically Euclidean Static Vacuum Space-Time, Gen. Relativ. Gravit. 19 (1987) 147–154, https://doi.org/10.1007/BF00770326. In the proof of Theorem 1.1, pp. 23–24 of the preprint, the rescaled end has zero mass by the ADM–Komar identity. R. Beig, Arnowitt–Deser–Misner energy and g00, Phys. Lett. A 69 (1978) 153–155, https://doi.org/10.1016/0375-9601(78)90198-6.

import Definitions.hex_fe.hex_97.Def_NoHair_staticSliceADM

open NoHair Filter Set
open scoped Topology ContDiff Manifold

theorem NoHair.regular_static_vacuum_positive_end_zero_mass {M : Type*} [TopologicalSpace M]
    [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M] (g : BilinField M) (φ : ℝ → M → M) (D : Set M)
    (c : RegularStaticSliceCoordinates g φ D) :
    Tendsto (staticADMFlux (staticPositiveMetric c.N c.h)) atTop (𝓝 0) := by sorry
