-- Prove2me | Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
-- name    : FractionalTorusHeatTrace.classicalThetaTrace_poisson_identity
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:15:38.049817+00:00
-- url     : https://prove2.me/theorems/4560977c-61fb-5fe1-b787-5abeec8357bf
-- title:
--   Classical lattice theta inversion via $d$-dimensional Poisson summation
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with covolume $\operatorname{vol}(\mathbb{T}^d)$, and let $s > 0$. Then both the spectral sum $\Theta_{\Lambda^*}(s) = \sum_{k \in \Lambda^*} e^{-4\pi^2 s \|k\|^2}$ and the nonzero spatial sum $\sum_{n \in \Lambda \setminus \{0\}} e^{-\|n\|^2/(4s)}$ converge unconditionally, and
--
--   $$\Theta_{\Lambda^*}(s) = 1 + \sum_{k \in \Lambda^* \setminus \{0\}} e^{-4\pi^2 s \|k\|^2} = \operatorname{vol}(\mathbb{T}^d)\,(4\pi s)^{-d/2}\left(1 + \sum_{n \in \Lambda \setminus \{0\}} e^{-\|n\|^2/(4s)}\right).$$
--
--   This is the classical Epstein–Jacobi theta inversion identity, providing the dual spatial kernel integrated in the small-$u$ sector of the scale-split trace formula.
--
--   **Formalization Note** Connects `classicalThetaTrace` and `dualSpatialNonzeroSum` from `Def_FractionalTorusHeatTrace_Lattice`.
-- source:
--   Epstein 1903, Math. Ann. 56, pp. 615-644 (doi:10.1007/BF01444309)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem classicalThetaTrace_poisson_identity
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (s : ℝ) (hs : 0 < s) :
    Summable (fun k : dualLattice Λ =>
      Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ∧
    Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * s))) ∧
    classicalThetaTrace Λ s = 1 + spectralNonzeroSum Λ s ∧
    classicalThetaTrace Λ s =
      torusCovolume Λ * (4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ s) := by sorry

end FractionalTorusHeatTrace
