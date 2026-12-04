-- Prove2me | Theorems.hex_36.hex_a6.Thm_P2M_GlobalTheory_CoreHt_RowsRangeS_b__pos_175a2f622a29
-- name    : P2M_GlobalTheory_CoreHt_RowsRangeS_b__pos_175a2f622a29
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:45:31.776482+00:00
-- url     : https://prove2.me/theorems/36a670cc-3360-5e4b-84c2-0b0c71acdf3a
-- title:
--   P2 M Global Theory Core Ht Rows Range S b  pos 175a2f622a29: P2 M Global Theory Core Ht Rows Range S b  pos 175a2f622a29
-- statement:
--   The P2 M Global Theory Core Ht Rows Range S b  pos 175a2f622a29 construction uses the P2 M Global Theory Core Ht Rows Range S b  pos 175a2f622a29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L20-L24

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

theorem P2M_GlobalTheory_CoreHt_RowsRangeS_b__pos_175a2f622a29 (L : SizeData₂ D) : 0 < L.sc.b' := by sorry

alias «GlobalTheory».«CoreHt».«RowsRangeS».«b'_pos» := P2M_GlobalTheory_CoreHt_RowsRangeS_b__pos_175a2f622a29
