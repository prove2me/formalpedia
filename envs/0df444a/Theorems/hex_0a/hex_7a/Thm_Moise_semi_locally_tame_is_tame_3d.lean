-- Prove2me | Theorems.hex_0a.hex_7a.Thm_Moise_semi_locally_tame_is_tame_3d
-- name    : Moise.semi_locally_tame_is_tame_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:22:45.51416+00:00
-- url     : https://prove2.me/theorems/0a7aa399-1f91-5e9d-b08c-9c04624ca280
-- title:
--   Semi-Locally Tame Implies Tame in 3-Manifolds (Theorem 36.3)
-- statement:
--   In a PL $3$-manifold $|K|$ without boundary, if $L \subseteq |K|$ is closed and semi-locally tame, then for every open $V \supseteq L$ and $\psi \gg 0$ on $V$, there exists a self-homeomorphism $g' : |K| \simeq_t |K|$ fixing $|K| \setminus V$ pointwise, $\psi$-close to the identity on $V$, such that $g'(L)$ is a polyhedron in $K$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 36, Theorem 36.3, p. 254

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D

namespace Moise

theorem semi_locally_tame_is_tame_3d {m : ℕ}
    (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K) (hnobd : manifoldBoundary 3 K.polyhedron = ∅)
    (L : Set K.polyhedron) (hL_closed : IsClosed L) (hslt : IsSemiLocallyTameIn K L)
    (V : Set K.polyhedron) (hV_open : IsOpen V) (hLV : L ⊆ V)
    (ψ : V → ℝ) (hψ : IsStronglyPositive ψ) :
    ∃ g' : K.polyhedron ≃ₜ K.polyhedron,
      IsPolyhedronIn K (g' '' L) ∧
      (∀ x : K.polyhedron, x ∉ V → g' x = x) ∧
      (∀ x : V, dist x.1.1 (g' x.1).1 < ψ x) := by sorry

end Moise
