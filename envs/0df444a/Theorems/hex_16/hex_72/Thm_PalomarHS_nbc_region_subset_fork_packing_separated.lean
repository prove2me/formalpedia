-- Prove2me | Theorems.hex_16.hex_72.Thm_PalomarHS_nbc_region_subset_fork_packing_separated
-- name    : PalomarHS.nbc_region_subset_fork_packing_separated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:24.749135+00:00
-- url     : https://prove2.me/theorems/16727ff6-4acd-5eed-b10a-8bb1880d6710
-- title:
--   Palomar HS: nbc region subset fork packing separated
-- statement:
--   The Palomar HS construction uses the nbc region subset fork packing separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L69-L77
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L69-L77

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.nbc_region_subset_fork_packing_separated
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      hardSphereForkPackingSeparatedRegion P := by sorry
