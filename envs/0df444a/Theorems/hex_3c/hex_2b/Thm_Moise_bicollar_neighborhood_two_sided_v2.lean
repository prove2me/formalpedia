-- Prove2me | Theorems.hex_3c.hex_2b.Thm_Moise_bicollar_neighborhood_two_sided_v2
-- name    : Moise.bicollar_neighborhood_two_sided_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:07:01.344803+00:00
-- url     : https://prove2.me/theorems/3c2bd30b-dc80-510c-a2f9-a3c73137e240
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

theorem bicollar_neighborhood_two_sided_v2 {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K)
    (L : EuclideanComplex m) (hL_fin : L.IsFinite) (hL_sub : L.simplices ⊆ K.simplices)
    (hL_man : IsTriangulatedManifold 2 L)
    (hL_nobd : manifoldBoundary 2 L.polyhedron = ∅)
    (hL_int : L.polyhedron ⊆ Subtype.val '' manifoldInterior 3 K.polyhedron)
    (h2s : IsTwoSidedIn (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron)) :
    ∃ (W : Set K.polyhedron),
      IsOpen W ∧ (Subtype.val ⁻¹' L.polyhedron : Set K.polyhedron) ⊆ W ∧
      ∃ (φ : L.polyhedron × Set.Ioo (-1 : ℝ) 1 ≃ₜ W),
        ∀ x : L.polyhedron, (φ (x, ⟨0, by norm_num⟩)).1.1 = x.1 := by sorry

end Moise
