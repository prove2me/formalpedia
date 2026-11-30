-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.deg_eq_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:45:57.49538+00:00
-- url     : https://prove2.me/submissions/5d054cfb-5d7f-4995-ba5d-33ff5ebe5f08

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
omit [IsFunctionField k K]
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (B : Type) [CommRing B] [Algebra k B] [Algebra B K]
    [IsScalarTower k B K] (v : Place k K) (hv : ∀ b : B, algebraMap B K b ∈ v.ring) (p : Ideal B)
    (hp : ∀ b, b ∈ p ↔ resHom B v hv b = 0) (hs : Function.Surjective (resHom B v hv)) :
    v.deg = Module.finrank k (B ⧸ p) := by
  have hker : RingHom.ker (resHom B v hv) = p := by
    ext b
    rw [RingHom.mem_ker, hp]
  rw [Place.deg, ← hker]
  exact (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.finrank_eq.symm
end PositivityTheory.HtPt.Plen
