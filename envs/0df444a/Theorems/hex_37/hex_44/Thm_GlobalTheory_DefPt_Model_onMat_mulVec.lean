-- Prove2me | Theorems.hex_37.hex_44.Thm_GlobalTheory_DefPt_Model_onMat_mulVec
-- name    : GlobalTheory.DefPt.Model.onMat_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:10.801364+00:00
-- url     : https://prove2.me/theorems/3744c398-2125-5406-b868-c4e883b22ef3
-- title:
--   Model: on Mat mul Vec
-- statement:
--   The Model construction uses the on Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L124-L130

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}

theorem GlobalTheory.DefPt.Model.onMat_mulVec (la : Fin n → ℕ) (f : nabla la ℂ) :
    onMat la *ᵥ (basis la ℂ).repr f = (onBasis la).repr (toSpace la f) := by sorry
