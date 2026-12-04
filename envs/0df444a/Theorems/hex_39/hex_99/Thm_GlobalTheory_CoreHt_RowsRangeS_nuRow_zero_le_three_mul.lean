-- Prove2me | Theorems.hex_39.hex_99.Thm_GlobalTheory_CoreHt_RowsRangeS_nuRow_zero_le_three_mul
-- name    : GlobalTheory.CoreHt.RowsRangeS.nuRow_zero_le_three_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:45:40.437854+00:00
-- url     : https://prove2.me/theorems/399977a4-0e63-5e0d-ae8c-90309da4e5a4
-- title:
--   Rows Range S: nu Row zero le three mul
-- statement:
--   The Rows Range S construction uses the nu Row zero le three mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L83-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L83-L139

import Mathlib
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt GlobalTheory.CoreHt.RowsRangeS
variable {D : D7}
variable {D : D7}

theorem GlobalTheory.CoreHt.RowsRangeS.nuRow_zero_le_three_mul (large₂ : SizeData₂ D) (P : ParameterChoice' D large₂) (hb : ∀ t, (large₂.bT t : ℝ) ≤ 2 * large₂.sc.b')
    (hT : ThickUp large₂) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) :
    DV.nuRow D u (i + 1) τ 0 ≤ 3 * large₂.sc.a := by sorry
