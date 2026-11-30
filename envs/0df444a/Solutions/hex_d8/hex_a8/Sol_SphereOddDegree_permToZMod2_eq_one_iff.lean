-- Prove2me | solution 1 for SphereOddDegree.permToZMod2_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:33:43.87442+00:00
-- url     : https://prove2.me/submissions/1eff767c-1409-4e8d-943c-ddc437a1324a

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
theorem _root_.solution {α : Type*} [Finite α] (h : Nat.card α = 2)
    (p : Equiv.Perm α) : permToZMod2 p = 1 ↔ p = 1 := by
  refine ⟨fun hp => permToZMod2_injective h ?_, fun hp => by rw [hp, map_one]⟩
  rw [hp, map_one]
end SphereOddDegree
