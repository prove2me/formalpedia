-- Prove2me | Theorems.hex_42.hex_a3.Thm_P2M_GlobalTheory_SkewMove_zeroAt_zero__12972cab90d1
-- name    : P2M_GlobalTheory_SkewMove_zeroAt_zero__12972cab90d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:56:23.6142+00:00
-- url     : https://prove2.me/theorems/42a3a93c-0212-5121-8210-edcba6b057a4
-- title:
--   P2 M Global Theory Skew Move zero At zero  12972cab90d1: P2 M Global Theory Skew Move zero At zero  12972cab90d1
-- statement:
--   The P2 M Global Theory Skew Move zero At zero  12972cab90d1 construction uses the P2 M Global Theory Skew Move zero At zero  12972cab90d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L198-L199

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}

theorem P2M_GlobalTheory_SkewMove_zeroAt_zero__12972cab90d1 (D : D7) (q : ℕ) : ZeroAt D q 0 := by sorry

alias «GlobalTheory».«SkewMove».«zeroAt_zero'» := P2M_GlobalTheory_SkewMove_zeroAt_zero__12972cab90d1
