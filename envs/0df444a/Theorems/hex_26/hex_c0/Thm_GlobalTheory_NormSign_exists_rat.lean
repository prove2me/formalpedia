-- Prove2me | Theorems.hex_26.hex_c0.Thm_GlobalTheory_NormSign_exists_rat
-- name    : GlobalTheory.NormSign.exists_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:38:00.236897+00:00
-- url     : https://prove2.me/theorems/26c05daa-97ae-5cd1-876d-3e26fd4b44ba
-- title:
--   Norm Sign: exists rat
-- statement:
--   The Norm Sign construction uses the exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L201-L207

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

theorem GlobalTheory.NormSign.exists_rat {R : Ranks} (H : Host R) {x : H.E} (hx : ∀ g, H.sigmaOf g x = x) :
    ∃ r : ℚ, (r : H.E) = x := by sorry
