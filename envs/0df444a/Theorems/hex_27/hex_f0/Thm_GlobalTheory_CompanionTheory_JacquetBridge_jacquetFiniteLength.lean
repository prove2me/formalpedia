-- Prove2me | Theorems.hex_27.hex_f0.Thm_GlobalTheory_CompanionTheory_JacquetBridge_jacquetFiniteLength
-- name    : GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:00.038232+00:00
-- url     : https://prove2.me/theorems/27f0da36-4175-58c3-a8bb-428702090d2d
-- title:
--   Jacquet Bridge: jacquet Finite Length
-- statement:
--   The Jacquet Bridge construction uses the jacquet Finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean#L100-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean#L100-L132

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge

theorem GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.JacquetFiniteLength k := by sorry
