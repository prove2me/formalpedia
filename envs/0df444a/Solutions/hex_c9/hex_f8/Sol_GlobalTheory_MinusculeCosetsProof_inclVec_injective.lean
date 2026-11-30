-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.inclVec_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:12.005392+00:00
-- url     : https://prove2.me/submissions/26bd587b-89be-4bee-9178-ad9098b508a5

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
variable [IsLocalRing O]
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution (hinj : Function.Injective (algebraMap O F)) :
    Function.Injective (inclVec O F n) := by
  intro v w h
  funext i
  exact hinj (congrFun h i)
end GlobalTheory.MinusculeCosetsProof
