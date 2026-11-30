-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:49:55.841125+00:00
-- url     : https://prove2.me/submissions/f4124ffe-e3cc-4423-aacd-b2e69d5e69e6

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {n : ℕ}
    {f : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hsurj : Function.Surjective f) :
    Function.Surjective (inducedOnRP f hf) := by
  intro q
  obtain ⟨y, rfl⟩ := RP.exists_rep q
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨proj n x, inducedOnRP_comm f hf x⟩
end SphereOddDegree
