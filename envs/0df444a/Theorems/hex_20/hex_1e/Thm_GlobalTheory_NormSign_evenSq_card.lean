-- Prove2me | Theorems.hex_20.hex_1e.Thm_GlobalTheory_NormSign_evenSq_card
-- name    : GlobalTheory.NormSign.evenSq_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:46.04713+00:00
-- url     : https://prove2.me/theorems/201e450d-25ac-5a9d-b434-6719f3934f12
-- title:
--   Norm Sign: even Sq card
-- statement:
--   The Norm Sign construction uses the even Sq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L87-L114

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.evenSq_card {q d : ℕ} [Fact d.Prime] (h : HostHyp q d) {F : Type} [Field F] [Fintype F]
    {a b : F} (ha : a ^ 2 = -(q : F)) (hb : b ^ 2 = -(d : F)) : EvenSq d (Fintype.card F) := by sorry
