-- Prove2me | solution 1 for GlobalTheory.T.hasHartogsPropertyHeightOnePrimes_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:21.376485+00:00
-- url     : https://prove2.me/submissions/4ef9a28e-3453-4a1f-a575-18f37d8e8e8f

import Mathlib
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHartogsPropertyHeightOnePrimesOfFlat
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_95.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOne
import Definitions.hex_82.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHartogsPropertyHeightOnePrimesOfFlatStatement
import Theorems.hex_9e.hex_db.Thm_GlobalTheory_GoodEtale_hart_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B], GlobalTheory.GoodEtale.Hart A B B := by
  first | (exact @GlobalTheory.GoodEtale.hart_of_flat) | (exact GlobalTheory.GoodEtale.hart_of_flat) | (intros; apply GlobalTheory.GoodEtale.hart_of_flat  <;> assumption)
end _root_.GlobalTheory.T
