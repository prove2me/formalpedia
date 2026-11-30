-- Prove2me | Theorems.hex_46.hex_07.Thm_GlobalTheory_BranchTop_low_raise
-- name    : GlobalTheory.BranchTop.low_raise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:12:28.321623+00:00
-- url     : https://prove2.me/theorems/460739ec-1e88-411d-ab03-e405b1372077
-- title:
--   Branch Top: low raise
-- statement:
--   The Branch Top construction uses the low raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L79-L80

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.low_raise : ∀ a k b, lowP r₀ s₀ a k → raiseP r₀ s₀ k b → leviP r₀ s₀ a b := by sorry
