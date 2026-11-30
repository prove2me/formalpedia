-- Prove2me | solution 1 for NRR.IsPrimeEquivariant.zeroSet_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:25:19.106131+00:00
-- url     : https://prove2.me/submissions/5de4d40f-9d85-4a83-b459-a1c94f1708a0

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
namespace NRR
namespace IsPrimeEquivariant
theorem _root_.solution
    [MulAction (PrimeSymmetry hp) X]
    [Zero Y] [MulAction (PrimeSymmetry hp) Y]
    {f : X → Y} (hf : IsPrimeEquivariant (hp := hp) f)
    (hzero : ∀ g : PrimeSymmetry hp, g • (0 : Y) = 0) :
    IsPrimeInvariant (hp := hp) {x | f x = 0} := by
  intro g x hx
  change f (g • x) = 0
  rw [hf g x, hx]
  exact hzero g
end IsPrimeEquivariant
end NRR
