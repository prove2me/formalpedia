-- Prove2me | Theorems.hex_30.hex_ab.Thm_GlobalTheory_LinSys_isCoprime_of_not_le
-- name    : GlobalTheory.LinSys.isCoprime_of_not_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:50.726505+00:00
-- url     : https://prove2.me/theorems/30ab73a7-efb2-40b6-b64c-58af45a05bc8
-- title:
--   Lin Sys: is Coprime of not le
-- statement:
--   The Lin Sys construction uses the is Coprime of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearSystemMaximalDegreeFactorization.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearSystemMaximalDegreeFactorization.lean#L60-L64

import Mathlib
import Definitions.hex_d7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombinationStatement
import Definitions.hex_f1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurveStatement
import Definitions.hex_58.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMulStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDegreeLtTwoCorrectionSimpleZeroStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LinSys

theorem GlobalTheory.LinSys.isCoprime_of_not_le {A : Type} [CommRing A] {M D : Ideal A} (hM : M.IsMaximal)
    (h : ¬ D ≤ M) : IsCoprime M D := by sorry
