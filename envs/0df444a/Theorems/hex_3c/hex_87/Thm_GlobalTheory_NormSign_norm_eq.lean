-- Prove2me | Theorems.hex_3c.hex_87.Thm_GlobalTheory_NormSign_norm_eq
-- name    : GlobalTheory.NormSign.norm_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:37:09.002616+00:00
-- url     : https://prove2.me/theorems/3c87e3f9-c952-54d3-952d-d387fa71a6ed
-- title:
--   Norm Sign: norm eq
-- statement:
--   The Norm Sign construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L241-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L241-L250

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

theorem GlobalTheory.NormSign.norm_eq {R : Ranks} (H : Host R) {t : H.E} (ht : H.conj t = t) :
    ((Algebra.norm ℚ t : ℚ) : H.E) = (part H t (1, 1) * part H t (-1, 1)) ^ 2 := by sorry
