-- Prove2me | solution 1 for GlobalTheory.DetSqrtCover.nonempty_grpData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:39.223172+00:00
-- url     : https://prove2.me/submissions/d8a8dabd-288f-4fce-ba30-11cce31773b2

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.DetSqrtCover
namespace GlobalTheory.DetSqrtCover
theorem _root_.solution : ∀ p q : ℕ, Nonempty (GrpData p q) :=
  fun p q => ⟨grpOf p q MeasureTheory.Measure.haar⟩
end GlobalTheory.DetSqrtCover
