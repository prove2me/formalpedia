-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:34.733412+00:00
-- url     : https://prove2.me/submissions/11dde2b1-2302-4de2-93d0-26683bb88413

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    prefixBarycenter n π k =
      stdSimplex.map (S := ℝ) (prefixVertex n π k)
        (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := rfl
end SphereOddDegree.AffineBarycentricSubdivision
