-- Prove2me | Theorems.hex_04.hex_d1.Thm_Moise_cst_interpolation
-- name    : Moise.cst_interpolation
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:24:37.239461+00:00
-- url     : https://prove2.me/theorems/04d1d653-cf2a-518e-ae90-b17fae66aa19
-- title:
--   Polyhedral Solid Torus Interpolation (Theorem 30.7)
-- statement:
--   If $S_1, S_2 \subseteq \mathbb{R}^3$ are solid tori with $S_1 \subseteq \mathrm{Int}\,S_2$ and $\mathrm{Cl}(S_2 \setminus S_1)$ is a toroidal shell, then there exists a finite triangulated solid torus $S$ in $\mathbb{R}^3$ with $S_1 \subseteq \mathrm{Int}\,|S|$ and $|S| \subseteq \mathrm{Int}\,S_2$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 30, Theorem 30.7, p. 217

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem cst_interpolation
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (hS₁ : IsSolidTorus S₁) (hS₂ : IsSolidTorus S₂)
    (hsub : S₁ ⊆ interior S₂)
    (hshell : IsToroidalShell (closure (S₂ \ S₁))) :
    ∃ (S : EuclideanComplex 3),
      S.IsFinite ∧ IsTriangulatedManifold 3 S ∧ IsSolidTorus S.polyhedron ∧
      S₁ ⊆ interior S.polyhedron ∧ S.polyhedron ⊆ interior S₂ := by sorry

end Moise
