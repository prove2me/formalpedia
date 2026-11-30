-- Prove2me | Theorems.hex_00.hex_6b.Thm_GlobalTheory_OrbDesc_volRat_of_le
-- name    : GlobalTheory.OrbDesc.volRat_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:33.593417+00:00
-- url     : https://prove2.me/theorems/006b1357-7d5d-52a0-9679-6b20ae6077c3
-- title:
--   Orb Desc: vol Rat of le
-- statement:
--   The Orb Desc construction uses the vol Rat of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L79-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L79-L104

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc
variable {H : Type} [Group H]

theorem GlobalTheory.OrbDesc.volRat_of_le (U : Subgroup H) {W S : Subgroup H} (hWS : W ≤ S) (h : W.relIndex S ≠ 0) :
    GlobalTheory.LKLoc.volRat U W = (W.relIndex S : ℝ) * GlobalTheory.LKLoc.volRat U S := by sorry
