-- Prove2me | Theorems.hex_18.hex_f1.Thm_GlobalTheory_coinvariant_vanish_above_top_degree
-- name    : GlobalTheory.coinvariant_vanish_above_top_degree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:34.758704+00:00
-- url     : https://prove2.me/theorems/18f1102c-0d0d-5e09-b920-c5c347854f56
-- title:
--   Global Theory: coinvariant vanish above top degree
-- statement:
--   The Global Theory construction uses the coinvariant vanish above top degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighDegreeInPowerSumIdeal.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighDegreeInPowerSumIdeal.lean#L13-L43

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementaryStatement
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPsumEqSpanEsymm
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.coinvariant_vanish_above_top_degree :
    ∀ (N d : ℕ) (P : MvPolynomial (Fin N) ℝ), P.IsHomogeneous d → N * (N - 1) / 2 < d →
      P ∈ Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) := by sorry
