-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_measure_le_forkAvoidance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:16.479861+00:00
-- url     : https://prove2.me/submissions/1a30a940-29da-4a9d-aa6d-86db7b065442

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_c7.hex_4f.Thm_HsVirial_hardSphere_nbc_region_subset_forkAvoidance

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      volume (hardSphereForkAvoidanceRegion T P) := by
  exact measure_mono (hardSphere_nbc_region_subset_forkAvoidance hP)
end HsVirial
