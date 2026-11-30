-- Prove2me | Theorems.hex_2c.hex_1e.Thm_GlobalTheory_eval_transvection_polynomial_neg_X_entry
-- name    : GlobalTheory.eval_transvection_polynomial_neg_X_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:03:14.654852+00:00
-- url     : https://prove2.me/theorems/2c1e5bb0-6ea1-4374-83d8-90435d09b130
-- title:
--   Global Theory: eval transvection polynomial neg X entry
-- statement:
--   The Global Theory construction uses the eval transvection polynomial neg X entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialRepTransvectionEntries.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialRepTransvectionEntries.lean#L12-L15

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory

theorem GlobalTheory.eval_transvection_polynomial_neg_X_entry {n : ℕ} (i j : Fin n) (c : ℂ) (a b : Fin n) :
    Polynomial.eval c ((transvection i j (-Polynomial.X : Polynomial ℂ)) a b) = transvection i j (-c) a b := by sorry
