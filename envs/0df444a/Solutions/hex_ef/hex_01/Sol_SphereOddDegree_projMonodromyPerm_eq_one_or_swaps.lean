-- Prove2me | solution 1 for SphereOddDegree.projMonodromyPerm_eq_one_or_swaps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:46:23.040637+00:00
-- url     : https://prove2.me/submissions/1627dabe-cf47-48f1-a4b7-21746a9866ed

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Theorems.hex_e5.hex_9d.Thm_SphereOddDegree_perm_two_eq_one_or_fixedpointfree
import Theorems.hex_d1.hex_ac.Thm_SphereOddDegree_proj_fiber_nat_card_eq_two


set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x : RP n}
    (γ : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n γ = 1 ∨ ∀ e, projMonodromyPerm n γ e ≠ e :=
  perm_two_eq_one_or_fixedpointfree (proj_fiber_nat_card_eq_two x) (projMonodromyPerm n γ)
end SphereOddDegree
