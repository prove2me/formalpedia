-- Prove2me | Theorems.hex_41.hex_6a.Thm_GlobalTheory_SchrPairing_pairCLM_apply
-- name    : GlobalTheory.SchrPairing.pairCLM_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:25:07.669563+00:00
-- url     : https://prove2.me/theorems/416a4564-b77e-5873-b02f-68ade76972d1
-- title:
--   Schr Pairing: pair CLM apply
-- statement:
--   The Schr Pairing construction uses the pair CLM apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L20-L20

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairing.pairCLM_apply {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (b : V) : pairCLM hP b = pairR hP b := by sorry
