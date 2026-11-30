-- Prove2me | solution 1 for NRR.foxNeuwirthPhase5_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:45:13.246741+00:00
-- url     : https://prove2.me/submissions/92780249-188f-4852-a15b-6984c360fd33

import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_84.hex_28.Def_NRR_PrimePolyhedron_FoxNeuwirth_Phase5Complete

set_option autoImplicit true
open NRR
variable {p : ℕ}
attribute [instance]
  FoxNeuwirthPhase5Data.topCellFintype
  FoxNeuwirthPhase5Data.topCellDecidableEq
namespace NRR
theorem _root_.solution
    (hp : Nat.Prime p) :
    Nonempty (FoxNeuwirthPhase5Data hp) :=
  ⟨foxNeuwirthPhase5Data hp⟩
end NRR
