-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereForkPackingBlockMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:23.862229+00:00
-- url     : https://prove2.me/submissions/02d2a8c9-c057-4706-9e42-03d9a4f1aaec

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_00.hex_b1.Thm_HsVirial_measurePreserving_hardSphereForkPackingRawBlockMap
import Theorems.hex_d9.hex_06.Thm_HsVirial_measurePreserving_hardSphereForkPackingSignedBlockMap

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
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingBlockMap hT hP)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))) := by
  change MeasurePreserving
    ((hardSphereForkPackingSignedBlockMap hT hP) ∘
      (hardSphereForkPackingRawBlockMap hT hP)) volume volume
  exact (measurePreserving_hardSphereForkPackingSignedBlockMap hT hP).comp
    (measurePreserving_hardSphereForkPackingRawBlockMap hT hP)
end HsVirial
