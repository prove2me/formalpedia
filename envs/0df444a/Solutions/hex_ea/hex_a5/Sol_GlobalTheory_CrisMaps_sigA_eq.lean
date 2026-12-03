-- Prove2me | solution 1 for GlobalTheory.CrisMaps.sigA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:50.243279+00:00
-- url     : https://prove2.me/submissions/6638e79d-b083-4c45-a64c-157b472d3b74

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisMaps
theorem _root_.solution (g : Per.Gq l) : sigA g = gal g := rfl
end GlobalTheory.CrisMaps
