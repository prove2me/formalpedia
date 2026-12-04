-- Prove2me | Theorems.hex_0b.hex_2b.Thm_GlobalTheory_IncrZero_triM_diag
-- name    : GlobalTheory.IncrZero.triM_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:12:01.044402+00:00
-- url     : https://prove2.me/theorems/0b2b091e-0fd6-55e4-ba99-40d00d5996ff
-- title:
--   Incr Zero: tri M diag
-- statement:
--   The Incr Zero construction uses the tri M diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L157-L165

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
variable {S : Type} [CommRing S] {n : ℕ} (i j : Fin n)
variable {i j}

theorem GlobalTheory.IncrZero.triM_diag (hij : i ≠ j) (x ξ : S) (k : Fin n) :
    triM i j x ξ k k = if k = i then x else if k = j then -ξ else 1 := by sorry
