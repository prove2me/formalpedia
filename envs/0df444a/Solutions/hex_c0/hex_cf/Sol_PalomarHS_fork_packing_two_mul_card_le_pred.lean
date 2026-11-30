-- Prove2me | solution 1 for PalomarHS.fork_packing_two_mul_card_le_pred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:12.248715+00:00
-- url     : https://prove2.me/submissions/4ff07056-7928-40cd-9ba5-aa5f1994e855

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_0c.hex_0b.Thm_HsVirial_hardSphereForkPacking_two_mul_card_le_pred


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    2 * P.card ≤ k - 1 := by
  exact hardSphereForkPacking_two_mul_card_le_pred hP
end PalomarHS
