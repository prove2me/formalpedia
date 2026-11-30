-- Prove2me | Theorems.hex_03.hex_3e.Thm_SphereOddDegree_projMonodromyEquiv_symm
-- name    : SphereOddDegree.projMonodromyEquiv_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:58:52.381957+00:00
-- url     : https://prove2.me/theorems/033e55c9-9888-5c8c-bdbe-7d533c4e6ee6
-- title:
--   Sphere Odd Degree: proj Monodromy Equiv symm
-- statement:
--   The inverse of the monodromy equivalence of `γ` is the monodromy equivalence
--   of the reverse path `γ.symm`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L248-L254
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L248-L254

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromyEquiv_symm (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) :
    (projMonodromyEquiv n γ).symm = projMonodromyEquiv n γ.symm := by sorry
