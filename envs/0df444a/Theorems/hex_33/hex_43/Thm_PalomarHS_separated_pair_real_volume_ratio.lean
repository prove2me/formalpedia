-- Prove2me | Theorems.hex_33.hex_43.Thm_PalomarHS_separated_pair_real_volume_ratio
-- name    : PalomarHS.separated_pair_real_volume_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:58.948837+00:00
-- url     : https://prove2.me/theorems/334355ae-6336-5802-8b21-cb3fcc8f69bb
-- title:
--   Palomar HS: separated pair real volume ratio
-- statement:
--   The Palomar HS construction uses the separated pair real volume ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L111-L115
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/Solution.lean#L111-L115

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory

theorem PalomarHS.separated_pair_real_volume_ratio :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion =
      (17 / 32 : ℝ) * hardSphereKappa ^ 2 := by sorry
