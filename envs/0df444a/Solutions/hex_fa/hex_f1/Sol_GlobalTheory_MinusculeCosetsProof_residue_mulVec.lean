-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.residue_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:37.723248+00:00
-- url     : https://prove2.me/submissions/813c52b6-7ba4-4cf5-b8c1-9dbfe559c8ee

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) O) (v : Fin n → O) :
    (fun i => residue O ((A *ᵥ v) i)) = A.map (residue O) *ᵥ fun i => residue O (v i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]
end GlobalTheory.MinusculeCosetsProof
