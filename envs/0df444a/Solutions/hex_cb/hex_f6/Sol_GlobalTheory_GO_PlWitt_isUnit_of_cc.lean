-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.isUnit_of_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:40:22.915093+00:00
-- url     : https://prove2.me/submissions/868b01d2-0fba-46a6-b260-2d348d9123c6

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
namespace GlobalTheory.GO.PlWitt
theorem _root_.solution {x : Wn p n} (h : WittVector.constantCoeff x ≠ 0) : IsUnit x :=
  WittVector.isUnit_of_coeff_zero_ne_zero _ h
end GlobalTheory.GO.PlWitt
