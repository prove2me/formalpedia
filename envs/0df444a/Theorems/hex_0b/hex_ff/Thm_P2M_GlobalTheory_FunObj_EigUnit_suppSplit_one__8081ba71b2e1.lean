-- Prove2me | Theorems.hex_0b.hex_ff.Thm_P2M_GlobalTheory_FunObj_EigUnit_suppSplit_one__8081ba71b2e1
-- name    : P2M_GlobalTheory_FunObj_EigUnit_suppSplit_one__8081ba71b2e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:37:51.8342+00:00
-- url     : https://prove2.me/theorems/0bff5eda-065e-53f0-a0e2-2a8d9cd9a93f
-- title:
--   P2 M Global Theory Fun Obj Eig Unit supp Split one  8081ba71b2e1: P2 M Global Theory Fun Obj Eig Unit supp Split one  8081ba71b2e1
-- statement:
--   The P2 M Global Theory Fun Obj Eig Unit supp Split one  8081ba71b2e1 construction uses the P2 M Global Theory Fun Obj Eig Unit supp Split one  8081ba71b2e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilIntegralPointSkewLatticeUnitVectorSameEigen.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilIntegralPointSkewLatticeUnitVectorSameEigen.lean#L84-L85

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise nonZeroDivisors
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.EigUnit

theorem P2M_GlobalTheory_FunObj_EigUnit_suppSplit_one__8081ba71b2e1 (D : D7) (N : ℕ) : SuppSplit D ((1 : GA D N) : GL (Fin N) (AE D)) := by sorry

alias «GlobalTheory».«FunObj».«EigUnit».«suppSplit_one'» := P2M_GlobalTheory_FunObj_EigUnit_suppSplit_one__8081ba71b2e1
