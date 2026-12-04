-- Prove2me | Theorems.hex_12.hex_f3.Thm_GlobalTheory_WeylCellRankOne_diag_mul_eq_one
-- name    : GlobalTheory.WeylCellRankOne.diag_mul_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:31.495656+00:00
-- url     : https://prove2.me/theorems/12f33b12-95e8-564b-b981-706d88a1e492
-- title:
--   Weyl Cell Rank One: diag mul eq one
-- statement:
--   The Weyl Cell Rank One construction uses the diag mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L28-L34

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_2b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIff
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
open GlobalTheory.WeylCellRankOne
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.WeylCellRankOne.diag_mul_eq_one {s : Equiv.Perm (Fin n)} {y : GL (Fin n) L} (hy : IsWeylRep s y) (i : Fin n) :
    ((y⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (s i) *
        (y : Matrix (Fin n) (Fin n) L) (s i) i = 1 := by sorry
