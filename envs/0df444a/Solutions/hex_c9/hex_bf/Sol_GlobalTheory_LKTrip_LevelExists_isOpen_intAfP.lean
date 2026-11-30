-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.isOpen_intAfP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:27.839971+00:00
-- url     : https://prove2.me/submissions/1f5c6727-9d7d-4ad1-a451-56974d0ba5cd

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution (p : ℕ) : IsOpen (intAfP p : Set (AfP p)) := by
  exact RestrictedProduct.isOpen_forall_mem
    (R := fun w : AwayP p => w.1.adicCompletion ℚ)
    (A := fun w => (w.1.adicCompletionIntegers ℚ : Set (w.1.adicCompletion ℚ)))
    (fun w => Valued.isOpen_valuationSubring (w.1.adicCompletion ℚ))
end GlobalTheory.LKTrip.LevelExists
