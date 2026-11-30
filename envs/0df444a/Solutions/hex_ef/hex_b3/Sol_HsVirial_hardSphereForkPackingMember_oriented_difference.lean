-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingMember_oriented_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:50.08913+00:00
-- url     : https://prove2.me/submissions/bc051ba3-b99e-4813-9dbb-bf104ed34b23

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_66.hex_96.Thm_HsVirial_hardSphereForkMember_oriented_difference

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
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P)
    (i : Fin P.card) (j : Fin 2) (r : HardSphereConfiguration k 3) :
    (if hardSphereForkPackingMemberReversed hT hP i j then
        -hardSphereTreeDifference hT r
          (hardSphereForkPackingMemberIndexFin hT hP (i, j))
      else
        hardSphereTreeDifference hT r
          (hardSphereForkPackingMemberIndexFin hT hP (i, j))) =
      hardSpherePosition r
          (hardSphereForkMemberVertex (P.equivFin.symm i).val j) -
        hardSpherePosition r (P.equivFin.symm i).val.1 := by
  exact hardSphereForkMember_oriented_difference hP
    (P.equivFin.symm i).property j
    (hardSphereForkMemberEdge_mem hP (P.equivFin.symm i).property j) r
end HsVirial
