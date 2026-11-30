-- Prove2me | Theorems.hex_10.hex_f2.Thm_GlobalTheory_UPel_HT_Datum_isSemisimpleRing_algO
-- name    : GlobalTheory.UPel.HT.Datum.isSemisimpleRing_algO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:04:10.262103+00:00
-- url     : https://prove2.me/theorems/10f28f7d-195c-5d96-9d87-f0f729002fba
-- title:
--   Datum: is Semisimple Ring alg O
-- statement:
--   The Datum construction uses the is Semisimple Ring alg O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L244-L246

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Datum.isSemisimpleRing_algO (D : Datum p) : IsSemisimpleRing D.algO := by sorry
