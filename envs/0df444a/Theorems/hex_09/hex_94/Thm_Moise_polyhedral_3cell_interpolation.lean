-- Prove2me | Theorems.hex_09.hex_94.Thm_Moise_polyhedral_3cell_interpolation
-- name    : Moise.polyhedral_3cell_interpolation
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T10:58:18.757126+00:00
-- url     : https://prove2.me/theorems/0994fad2-77f1-5e3c-b9e5-7dbdfc37841f
-- title:
--   Polyhedral 3-Cell Interpolation (Theorem 30.5)
-- statement:
--   If $C_1, C_2 \subseteq \mathbb{R}^3$ are $3$-cells with $C_1 \subseteq \mathrm{Int}\,C_2$ and $\mathrm{Cl}(C_2 \setminus C_1)$ is a spherical shell, then there exists a combinatorial $3$-cell $C$ in $\mathbb{R}^3$ with $C_1 \subseteq \mathrm{Int}\,|C|$ and $|C| \subseteq \mathrm{Int}\,C_2$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 30, Theorem 30.5, p. 217

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem polyhedral_3cell_interpolation
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (hC₁ : IsCell 3 C₁) (hC₂ : IsCell 3 C₂)
    (hsub : C₁ ⊆ interior C₂)
    (hshell : IsSphericalShell (closure (C₂ \ C₁))) :
    ∃ (C : EuclideanComplex 3),
      C.IsFinite ∧ IsCombinatorialCell 3 C ∧
      C₁ ⊆ interior C.polyhedron ∧ C.polyhedron ⊆ interior C₂ := by sorry

end Moise
