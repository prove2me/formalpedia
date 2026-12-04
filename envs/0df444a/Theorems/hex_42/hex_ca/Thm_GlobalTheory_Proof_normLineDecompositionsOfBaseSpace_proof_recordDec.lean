-- Prove2me | Theorems.hex_42.hex_ca.Thm_GlobalTheory_Proof_normLineDecompositionsOfBaseSpace_proof_recordDec
-- name    : GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.recordDec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:58.782495+00:00
-- url     : https://prove2.me/theorems/42ca7504-0b7c-5ed4-bc3c-2477177bf816
-- title:
--   norm Line Decompositions Of Base Space proof: record Dec
-- statement:
--   The norm Line Decompositions Of Base Space proof construction uses the record Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L66-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean#L66-L91

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents

theorem GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.recordDec (D : D7) : RecordDecSt D := by sorry
