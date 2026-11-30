-- Prove2me | Theorems.hex_24.hex_d2.Thm_GlobalTheory_FilCoeff_eval_binPoly
-- name    : GlobalTheory.FilCoeff.eval_binPoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:46.292842+00:00
-- url     : https://prove2.me/theorems/24d2584d-1d1f-5ac5-89e4-7b8b4990472f
-- title:
--   Fil Coeff: eval bin Poly
-- statement:
--   The Fil Coeff construction uses the eval bin Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L22-L46

import Mathlib
import Definitions.hex_60.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfEvalNatCastAdd
import Definitions.hex_11.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FilCoeff

theorem GlobalTheory.FilCoeff.eval_binPoly {R : Type} [CommRing R] (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    (y : R) (s : ℕ) (hy : y ^ s = 0) (k : ℕ) :
    (binPoly y s).eval ((k : ℕ) : R) = (1 + y) ^ k := by sorry
