-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPFiberEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:09.981342+00:00
-- url     : https://prove2.me/submissions/c65ef625-460e-485c-89f1-32232551a322

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass

set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    {q : RP n} (e : proj n ⁻¹' {q}) :
    inducedOnRPFiberEquiv n f hf q e = inducedOnRPFiberMap n f hf e := rfl
end SphereOddDegree
