-- Prove2me | solution 1 for HsVirial.hardSphereNBCRegion_real_volume_le_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:21.663669+00:00
-- url     : https://prove2.me/submissions/33612cf6-47e9-49d9-8a9d-75fdf5d05b14

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_0b.hex_20.Thm_HsVirial_hardSphereTreeRegion_volume_le_flatProductBallRegion
import Theorems.hex_f2.hex_73.Thm_HsVirial_hardSphereFlatProductBallRegion_measure_ne_top
import Theorems.hex_1d.hex_cb.Thm_HsVirial_hardSphereTreeRegion_real_volume_le_kappa
import Theorems.hex_d9.hex_35.Thm_HsVirial_hardSphere_nbc_region_subset_tree_region


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      hardSphereKappa ^ (k - 1) := by
  have htree_le := hardSphereTreeRegion_volume_le_flatProductBallRegion hT
  have htree_ne_top :
      (volume : Measure (HardSphereConfiguration k 3))
          (hardSphereTreeRegion T) ≠ ∞ := by
    exact (lt_of_le_of_lt htree_le
      (lt_top_iff_ne_top.mpr
        (hardSphereFlatProductBallRegion_measure_ne_top (k - 1)))).ne
  calc
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      (volume : Measure (HardSphereConfiguration k 3)).real
        (hardSphereTreeRegion T) := by
      apply ENNReal.toReal_mono htree_ne_top
      apply measure_mono
      intro r hr
      exact hardSphere_nbc_region_subset_tree_region hr
    _ ≤ hardSphereKappa ^ (k - 1) :=
      hardSphereTreeRegion_real_volume_le_kappa hT
end HsVirial
