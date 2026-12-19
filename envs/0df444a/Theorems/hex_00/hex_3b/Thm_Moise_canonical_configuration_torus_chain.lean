-- Prove2me | Theorems.hex_00.hex_3b.Thm_Moise_canonical_configuration_torus_chain
-- name    : Moise.canonical_configuration_torus_chain
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:28:33.191655+00:00
-- url     : https://prove2.me/theorems/003b711a-7def-5d04-8943-f0fad9a25866
-- title:
--   Canonical Configuration of Solid Tori (Theorems 31.1–31.3)
-- statement:
--   Given a chain of $k$ nested toroidal-shell pairs $(S_1(i), S_2(i))$ in $\mathbb{R}^3$ with $S_2(i) \cap S_2(j) = \emptyset$ for $j \ge i + 2$, there exist interpolating polyhedral solid tori $S(i)$ with $|S(i)| \cap |S(j)| = \emptyset$ for $j \ge i + 2$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 31, Theorems 31.1–31.3, p. 221

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem canonical_configuration_torus_chain (k : ℕ)
    (S₁ S₂ : Fin k → Set (EuclideanSpace ℝ (Fin 3)))
    (hS₁ : ∀ i, IsSolidTorus (S₁ i)) (hS₂ : ∀ i, IsSolidTorus (S₂ i))
    (hsub : ∀ i, S₁ i ⊆ interior (S₂ i))
    (hshell : ∀ i, IsToroidalShell (closure (S₂ i \ S₁ i)))
    (hdisj : ∀ i j : Fin k, i.1 + 2 ≤ j.1 → Disjoint (S₂ i) (S₂ j)) :
    ∃ (S : Fin k → EuclideanComplex 3),
      (∀ i, (S i).IsFinite ∧ IsTriangulatedManifold 3 (S i) ∧ IsSolidTorus (S i).polyhedron ∧
        S₁ i ⊆ interior (S i).polyhedron ∧ (S i).polyhedron ⊆ interior (S₂ i)) ∧
      (∀ i j : Fin k, i.1 + 2 ≤ j.1 → Disjoint (S i).polyhedron (S j).polyhedron) := by sorry

end Moise
