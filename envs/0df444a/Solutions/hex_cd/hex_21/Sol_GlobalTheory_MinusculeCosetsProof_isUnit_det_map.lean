-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.isUnit_det_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:19.518132+00:00
-- url     : https://prove2.me/submissions/a4921860-5373-4352-ae11-435a18d67ca3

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
theorem _root_.solution (k : GL (Fin n) O) :
    IsUnit ((k : Matrix (Fin n) (Fin n) O).map (residue O)).det := by
  have := (Matrix.GeneralLinearGroup.map (residue O) k).isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).1 this
end GlobalTheory.MinusculeCosetsProof
