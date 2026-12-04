-- Prove2me | Theorems.hex_06.hex_f4.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_covolume_inv
-- name    : FractionalTorusHeatTrace.dualLattice_isZLattice_and_covolume_inv
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T09:32:37.765025+00:00
-- url     : https://prove2.me/theorems/06f470f1-8b54-5626-a15d-e399d3351eab
-- title:
--   Dual lattice admissibility and covolume reciprocity $\operatorname{vol}(\mathbb{R}^d/\Lambda^*) = \operatorname{vol}(\mathbb{R}^d/\Lambda)^{-1}$
-- statement:
--   Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with covolume $\operatorname{vol}(\mathbb{R}^d / \Lambda)$ and dual lattice $\Lambda^* = \{ k \in \mathbb{R}^d : \langle k, v\rangle \in \mathbb{Z}\ \forall v \in \Lambda\}$. Then $\Lambda^*$ is itself a discrete full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^d$ and its covolume satisfies the reciprocity identity
--
--   $$\operatorname{vol}(\mathbb{R}^d / \Lambda^*) = \operatorname{vol}(\mathbb{R}^d / \Lambda)^{-1}.$$
--
--   This algebraic and Haar-measure lemma isolates dual-basis existence and determinant reciprocity for reuse across Poisson summation and heat trace arguments.
--
--   **Formalization Note** Uses Mathlib's `IsZLattice ℝ Λ` and `ZLattice.covolume Λ volume` on `EuclideanSpace ℝ (Fin d)`.
-- source:
--   Epstein 1903 (doi:10.1007/BF01444309); Cassels, An Introduction to the Geometry of Numbers

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem dualLattice_isZLattice_and_covolume_inv
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) ∧
    (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
    torusCovolume (dualLattice Λ) = (torusCovolume Λ)⁻¹ := by sorry

end FractionalTorusHeatTrace
