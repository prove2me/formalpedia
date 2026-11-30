-- Prove2me | Theorems.hex_2d.hex_97.Thm_GlobalTheory_KroneckerCongruence_ent_toGQ
-- name    : GlobalTheory.KroneckerCongruence.ent_toGQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:24:53.324832+00:00
-- url     : https://prove2.me/theorems/2d97194f-1de0-4698-8459-26d85cc3bbfe
-- title:
--   Kronecker Congruence: ent to GQ
-- statement:
--   The Kronecker Congruence construction uses the ent to GQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L121-L122

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence

theorem GlobalTheory.KroneckerCongruence.ent_toGQ (m : Matrix (Fin 2) (Fin 2) ℤ) (h : 0 < m.det) (i j : Fin 2) : ent (toGQ m) i j = (m i j : ℚ) := by sorry
