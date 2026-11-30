-- Prove2me | solution 1 for NRR.negativeOrthant_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:40:48.994878+00:00
-- url     : https://prove2.me/submissions/269a7531-d809-42c6-9b62-4f1c89b65824

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
namespace NRR
theorem _root_.solution (hp : Nat.Prime p) :
    IsPrimeInvariant (hp := hp) (negativeOrthant p) := by
  intro g v hv i
  exact hv _
end NRR
