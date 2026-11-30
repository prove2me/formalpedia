-- Prove2me | Theorems.hex_2b.hex_30.Thm_GlobalTheory_ScalarNewton_natDegree_adjugate_pmat_le
-- name    : GlobalTheory.ScalarNewton.natDegree_adjugate_pmat_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:00.56115+00:00
-- url     : https://prove2.me/theorems/2b3027e0-cfdd-52ce-b5db-b2b3ffb84670
-- title:
--   Scalar Newton: nat Degree adjugate pmat le
-- statement:
--   The Scalar Newton construction uses the nat Degree adjugate pmat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L162-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean#L162-L174

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarCapelliTruncatedPerelomovPopov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset Polynomial
open GlobalTheory GlobalTheory.ScalarNewton
open Matrix

theorem GlobalTheory.ScalarNewton.natDegree_adjugate_pmat_le (m : ℕ) (χ : Fin (m + 1) → ℂ) (i j : Fin (m + 1)) :
    ((pmat m χ).adjugate i j).natDegree ≤ m := by sorry
