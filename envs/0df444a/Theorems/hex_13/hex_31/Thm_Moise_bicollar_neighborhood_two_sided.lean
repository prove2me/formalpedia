-- Prove2me | Theorems.hex_13.hex_31.Thm_Moise_bicollar_neighborhood_two_sided
-- name    : Moise.bicollar_neighborhood_two_sided
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:30:52.191717+00:00
-- url     : https://prove2.me/theorems/1331ced7-377c-5fda-bbb6-f8a5f5b48f56
-- title:
--   Bicollar Neighborhood of a Two-Sided 2-Manifold (Theorem 26.3)
-- statement:
--   If $M^2 = |L|$ is a compact two-sided polyhedral $2$-manifold without boundary in $\mathrm{Int}\,|K|$, then $|L|$ has an open polyhedral neighborhood $W$ in $|K|$ homeomorphic to $|L| \times [-1, 1]$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 26, Theorem 26.3, p. 191

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem bicollar_neighborhood_two_sided {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K)
    (L : EuclideanComplex m) (hL_fin : L.IsFinite) (hL_sub : L.simplices ⊆ K.simplices)
    (hL_man : IsTriangulatedManifold 2 L)
    (hL_nobd : manifoldBoundary 2 L.polyhedron = ∅)
    (hL_int : L.polyhedron ⊆ Subtype.val '' manifoldInterior 3 K.polyhedron)
    (h2s : IsTwoSidedIn (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron)) :
    ∃ (W : Set K.polyhedron) (K_W : EuclideanComplex m),
      IsOpen W ∧ (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron) ⊆ W ∧
      K_W.polyhedron = Subtype.val '' W ∧
      ∃ (L_prod : EuclideanComplex (m + 1)),
        L_prod.polyhedron = (fun p : L.polyhedron × Set.Icc (-1 : ℝ) 1 =>
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
            (Fin.snoc p.1.1 p.2.1)) '' Set.univ ∧
        Nonempty (L_prod.polyhedron ≃ₜ W) := by sorry

end Moise
