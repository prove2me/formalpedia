-- Prove2me | Theorems.hex_0b.hex_b0.Thm_GlobalTheory_SchrPairing_pairR_apply
-- name    : GlobalTheory.SchrPairing.pairR_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:42.757121+00:00
-- url     : https://prove2.me/theorems/0bb050c6-e41e-5302-9691-4c480e03cdaf
-- title:
--   Schr Pairing: pair R apply
-- statement:
--   The Schr Pairing construction uses the pair R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRApply.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRApply.lean#L19-L19

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairing.pairR_apply {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (b y : V) : pairR hP b y = P y b := by sorry
