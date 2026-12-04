-- Prove2me | Theorems.hex_20.hex_16.Thm_GlobalTheory_ShellSum_mem_shell_iff
-- name    : GlobalTheory.ShellSum.mem_shell_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:45:19.438701+00:00
-- url     : https://prove2.me/theorems/2016394c-b4a1-5738-970d-154d7ff98273
-- title:
--   Shell Sum: mem shell iff
-- statement:
--   The Shell Sum construction uses the mem shell iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqRankOneFactorSL2OfGeometricOnShells.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqRankOneFactorSL2OfGeometricOnShells.lean#L54-L64

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_a5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqRankOneFactorSL2OfGeometricOnShells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.ShellSum
open Function

theorem GlobalTheory.ShellSum.mem_shell_iff {X : Type} {H : ℕ → Set X} (hmono : Monotone H) (j : ℕ) (x : X) :
    x ∈ shell H j ↔ x ∈ H j ∧ ∀ i < j, x ∉ H i := by sorry
