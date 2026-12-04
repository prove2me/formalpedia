-- Prove2me | Theorems.hex_22.hex_2c.Thm_GlobalTheory_LeviProj_comm_of_isSplit
-- name    : GlobalTheory.LeviProj.comm_of_isSplit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:41:40.546477+00:00
-- url     : https://prove2.me/theorems/222c77d3-fca5-5f2a-908e-eea2760cc408
-- title:
--   Levi Proj: comm of is Split
-- statement:
--   The Levi Proj construction uses the comm of is Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L83-L92

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LeviProj
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.LeviProj.comm_of_isSplit (hW : IsIsoFlag ε j W) {l t : UJ ε} {x : Fin a → ℝ} (hl : l ∈ flagM ε W)
    (ht : IsSplit ε W x t) : l * t = t * l := by sorry
