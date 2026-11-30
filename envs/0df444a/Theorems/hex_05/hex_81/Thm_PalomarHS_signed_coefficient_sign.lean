-- Prove2me | Theorems.hex_05.hex_81.Thm_PalomarHS_signed_coefficient_sign
-- name    : PalomarHS.signed_coefficient_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:23.4836+00:00
-- url     : https://prove2.me/theorems/05818886-a257-5abc-ad68-ace5b0179fb8
-- title:
--   Palomar HS: signed coefficient sign
-- statement:
--   The Palomar HS construction uses the signed coefficient sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L27-L56
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L27-L56

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.signed_coefficient_sign
    {k d : Nat} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    hardSphereBk (k := k) (d := d) =
      (-1 : ℝ) ^ (k - 1) * |hardSphereBk (k := k) (d := d)| := by sorry
