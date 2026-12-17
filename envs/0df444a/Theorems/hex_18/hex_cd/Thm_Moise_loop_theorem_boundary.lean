-- Prove2me | Theorems.hex_18.hex_cd.Thm_Moise_loop_theorem_boundary
-- name    : Moise.loop_theorem_boundary
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:29:06.870404+00:00
-- url     : https://prove2.me/theorems/18cd6aba-8660-5b83-9277-11270307f72d
-- title:
--   Loop Theorem, First Form (Theorem 25.2)
-- statement:
--   Let $K$ be an orientable triangulated $3$-manifold with boundary and $B$ a component of $\mathrm{Bd}\,|K|$. If $\ker(\pi_1(B) \to \pi_1(|K|))$ is nontrivial, then there exists an embedded polyhedral $2$-cell $\Delta$ in $|K|$ with $\partial \Delta = \Delta \cap \mathrm{Bd}\,|K| \subseteq B$ such that $\partial \Delta$ is not contractible in $B$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 25, Theorem 25.2 (C. Papakyriakopoulos), p. 182

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem loop_theorem_boundary {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K) (horient : IsOrientable3Complex K)
    (x₀ : K.polyhedron) (hx₀ : x₀ ∈ manifoldBoundary 3 K.polyhedron)
    (B : Set (manifoldBoundary 3 K.polyhedron))
    (hB : B = connectedComponent (⟨x₀, hx₀⟩ : manifoldBoundary 3 K.polyhedron))
    (hx₀B : (⟨x₀, hx₀⟩ : manifoldBoundary 3 K.polyhedron) ∈ B)
    (hker : ∃ α : FundamentalGroup B ⟨⟨x₀, hx₀⟩, hx₀B⟩,
      α ≠ 1 ∧ FundamentalGroup.map
        (⟨fun y : B => y.1.1, continuous_subtype_val.comp continuous_subtype_val⟩ :
          C(B, K.polyhedron))
        ⟨⟨x₀, hx₀⟩, hx₀B⟩ α = 1) :
    ∃ (Δ : EuclideanComplex 2) (_ : IsCombinatorialCell 2 Δ)
      (f : Δ.polyhedron → K.polyhedron),
      IsPLMap Δ K f ∧ Function.Injective f ∧
      (∀ x ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier,
        ∃ hx : x ∈ Δ.polyhedron, ∃ hbd : f ⟨x, hx⟩ ∈ manifoldBoundary 3 K.polyhedron,
          (⟨f ⟨x, hx⟩, hbd⟩ : manifoldBoundary 3 K.polyhedron) ∈ B) ∧
      ({y : Δ.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier} =
        f ⁻¹' manifoldBoundary 3 K.polyhedron) ∧
      ∃ (γ : Path (⟨⟨x₀, hx₀⟩, hx₀B⟩ : B) ⟨⟨x₀, hx₀⟩, hx₀B⟩),
        (∀ t, (γ t).1.1 ∈ f '' {y : Δ.polyhedron |
          y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier}) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by sorry

end Moise
