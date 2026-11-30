-- Prove2me | Theorems.hex_39.hex_61.Thm_GlobalTheory_MinusculeCosetsProof_inclVec_apply
-- name    : GlobalTheory.MinusculeCosetsProof.inclVec_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:38.491645+00:00
-- url     : https://prove2.me/theorems/3961f0cd-8d5c-5a7e-9294-7c7021ccfbc3
-- title:
--   Minuscule Cosets Proof: incl Vec apply
-- statement:
--   The Minuscule Cosets Proof construction uses the incl Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L19-L19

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

theorem GlobalTheory.MinusculeCosetsProof.inclVec_apply (v : Fin n → O) (i : Fin n) : inclVec O F n v i = algebraMap O F (v i) := by sorry
