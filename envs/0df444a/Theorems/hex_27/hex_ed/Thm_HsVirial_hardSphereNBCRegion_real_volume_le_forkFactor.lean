-- Prove2me | Theorems.hex_27.hex_ed.Thm_HsVirial_hardSphereNBCRegion_real_volume_le_forkFactor
-- name    : HsVirial.hardSphereNBCRegion_real_volume_le_forkFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:57.380351+00:00
-- url     : https://prove2.me/theorems/27ed70d0-7841-5e13-a9a7-180987cf2f32
-- title:
--   Hs Virial: hard Sphere NBCRegion real volume le fork Factor
-- statement:
--   The Hs Virial construction uses the hard Sphere NBCRegion real volume le fork Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L803-L837
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L803-L837

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereNBCRegion_real_volume_le_forkFactor {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      (17 / 32 : ℝ) ^ hardSphereNu T * hardSphereKappa ^ (k - 1) := by sorry
