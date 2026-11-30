-- Prove2me | solution 1 for GlobalTheory.Dec.IsOpOf.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:48:54.411769+00:00
-- url     : https://prove2.me/submissions/2f3d1bd3-bc4b-4021-91ba-99792ea2cbc1

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec
namespace GlobalTheory.Dec
namespace IsOpOf
theorem _root_.solution {G H : Type} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure G} {π : G → (H →L[ℂ] H)} {φ : G → ℂ} {T T' : H →L[ℂ] H}
    (h : IsOpOf μ π φ T) (h' : IsOpOf μ π φ T') : T = T' := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [h.2, h'.2]
end IsOpOf
end GlobalTheory.Dec
