-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_subset_forkPackingSeparatedRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:52.616335+00:00
-- url     : https://prove2.me/submissions/56ae50cc-9c4c-41f3-ae26-d218b2e0f7f2

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_c7.hex_4f.Thm_HsVirial_hardSphere_nbc_region_subset_forkAvoidance
import Theorems.hex_d2.hex_c5.Thm_HsVirial_hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance
import Theorems.hex_d9.hex_35.Thm_HsVirial_hardSphere_nbc_region_subset_tree_region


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
    nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      hardSphereForkPackingSeparatedRegion P := by
  intro r hr f hf
  exact hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance hP
    (hardSphere_nbc_region_subset_tree_region hr)
    (hardSphere_nbc_region_subset_forkAvoidance hP hr) hf
end HsVirial
