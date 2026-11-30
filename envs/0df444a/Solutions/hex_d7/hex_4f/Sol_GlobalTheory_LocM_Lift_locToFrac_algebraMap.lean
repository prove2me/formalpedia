-- Prove2me | solution 1 for GlobalTheory.LocM.Lift.locToFrac_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:57.774809+00:00
-- url     : https://prove2.me/submissions/187a33d3-cd47-4cd2-9316-502242b66cd1

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Lift
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.LocM.Lift
theorem _root_.solution (P : Ideal R) [P.IsPrime] (r : R) :
    locToFrac P (algebraMap R (Localization.AtPrime P) r) = algebraMap R (FractionRing R) r :=
  AlgHom.commutes _ r
end GlobalTheory.LocM.Lift
