-- Prove2me | Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
-- name    : ConstGapCircuits.CG.invariantProjector_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:57.097991+00:00
-- url     : https://prove2.me/theorems/264e1efa-7c11-5999-a826-3e63db86643d
-- title:
--   Haar averaging over the whole group is the projector onto invariant vectors
-- statement:
--   Let $G$ be a compact Hausdorff group with Haar probability measure $\mu_G$ and $\rho$ a continuous unitary representation of $G$ on $\mathbb C^d$. The invariant projector $\Pi_\rho=\int_G\rho(g)\,d\mu_G(g)$ satisfies $\Pi_\rho^2=\Pi_\rho=\Pi_\rho^\dagger$, $\rho(g)\Pi_\rho=\Pi_\rho$ for all $g\in G$, and
--
--   $$\Pi_\rho v=v\iff \rho(g)v=v\ \text{ for all } g\in G.$$
--
--   So $\Pi_\rho$ is the orthogonal projector onto the trivial isotypic component, (1.12) of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Section 1.4, eq. (1.12)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.invariantProjector_spec {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ρ : UnitaryRep G) :
    invariantProjector ρ * invariantProjector ρ = invariantProjector ρ ∧
    (invariantProjector ρ).IsHermitian ∧
    (∀ g : G, ((ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * invariantProjector ρ = invariantProjector ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (invariantProjector ρ) v = v ↔
      ∀ g : G, (Matrix.mulVec (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by sorry

end ConstGapCircuits
