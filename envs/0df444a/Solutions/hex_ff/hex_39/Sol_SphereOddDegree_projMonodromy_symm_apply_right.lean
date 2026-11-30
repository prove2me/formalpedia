-- Prove2me | solution 1 for SphereOddDegree.projMonodromy_symm_apply_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:08.599768+00:00
-- url     : https://prove2.me/submissions/f623b069-2576-4eac-87d3-1dc5c8174a63

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {y}) :
    projMonodromy n γ (projMonodromy n γ.symm e) = e := by
  rw [← projMonodromy_trans_apply, Path.Homotopic.Quotient.symm_trans,
    projMonodromy_refl_apply]
end SphereOddDegree
