-- Prove2me | Theorems.hex_3e.hex_48.Thm_GlobalTheory_span_psum_eq_span_esymm
-- name    : GlobalTheory.span_psum_eq_span_esymm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:16.834912+00:00
-- url     : https://prove2.me/theorems/3e4854f1-b08e-47b5-9af2-f2e2c5d1fde0
-- title:
--   Global Theory: span psum eq span esymm
-- statement:
--   The Global Theory construction uses the span psum eq span esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanPsumEqSpanEsymm.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanPsumEqSpanEsymm.lean#L9-L40

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPsumEqSpanEsymm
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

theorem GlobalTheory.span_psum_eq_span_esymm (N : ℕ) :
    Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) =
      Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) := by sorry
