-- Prove2me | solution 1 for GlobalTheory.MemLoc.KerAll.l_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:37.465142+00:00
-- url     : https://prove2.me/submissions/f6163e83-b334-45cf-9ede-2bff8dd505d6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.KerAll
open Ideal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.KerAll
theorem _root_.solution : (l : Per.OC l) ≠ 0 := by exact_mod_cast hl.out.ne_zero
end GlobalTheory.MemLoc.KerAll
