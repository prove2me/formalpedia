-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_eq_of_prefix_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:56.419853+00:00
-- url     : https://prove2.me/submissions/98a3ee17-53ee-4973-886e-69bc2396cd0c

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Theorems.hex_47.hex_d1.Thm_SphereOddDegree_AffineBarycentricSubdivision_stdSimplex_map_barycenter_equiv

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    {π π' : Equiv.Perm (Fin (n + 1))} {k : Fin (n + 1)}
    (e : Equiv.Perm (Fin (k.val + 1)))
    (h : ∀ t : Fin (k.val + 1),
      prefixVertex n π k t = prefixVertex n π' k (e t)) :
    prefixBarycenter n π k = prefixBarycenter n π' k := by
  classical
  unfold prefixBarycenter
  calc
    stdSimplex.map (S := ℝ) (prefixVertex n π k)
        (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))
        = stdSimplex.map (S := ℝ) ((prefixVertex n π' k) ∘ e)
          (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := by
            congr 1
            funext t
            exact h t
    _ = stdSimplex.map (S := ℝ) (prefixVertex n π' k)
          (stdSimplex.map (S := ℝ) e
            (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))) := by
            rw [stdSimplex.map_comp_apply]
    _ = stdSimplex.map (S := ℝ) (prefixVertex n π' k)
          (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := by
            rw [stdSimplex_map_barycenter_equiv e]
end SphereOddDegree.AffineBarycentricSubdivision
