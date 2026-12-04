-- Prove2me | Theorems.hex_16.hex_26.Thm_GlobalTheory_UnitaryIdemCut_bc_cutGL_eq_one
-- name    : GlobalTheory.UnitaryIdemCut.bc_cutGL_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:16:27.303417+00:00
-- url     : https://prove2.me/theorems/162608f1-3bd9-5939-8c6f-be6cf5db03ea
-- title:
--   Unitary Idem Cut: bc cut GL eq one
-- statement:
--   The Unitary Idem Cut construction uses the bc cut GL eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L38-L40

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryIdemCut
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnitaryIdemCut.bc_cutGL_eq_one (φ : A →+* B) (b : A) (hb : b * b = b) {g : GL n A} (hg : bc φ g = 1) :
    bc φ (cutGL b hb g) = 1 := by sorry
