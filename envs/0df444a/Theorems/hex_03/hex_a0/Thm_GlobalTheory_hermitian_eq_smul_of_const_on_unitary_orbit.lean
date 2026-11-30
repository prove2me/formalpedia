-- Prove2me | Theorems.hex_03.hex_a0.Thm_GlobalTheory_hermitian_eq_smul_of_const_on_unitary_orbit
-- name    : GlobalTheory.hermitian_eq_smul_of_const_on_unitary_orbit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:30.062634+00:00
-- url     : https://prove2.me/theorems/03a0dfcd-061e-5b14-ad71-432d8f969d2d
-- title:
--   Global Theory: hermitian eq smul of const on unitary orbit
-- statement:
--   The Global Theory construction uses the hermitian eq smul of const on unitary orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L181-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsometryApplyEqOfFormSubNeZero.lean#L181-L199

import Mathlib
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory

theorem GlobalTheory.hermitian_eq_smul_of_const_on_unitary_orbit :
    ∀ (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) (e : ℂ), e ≠ 0 → A.IsHermitian → B.IsHermitian → B.det ≠ 0 → (∀ u : Matrix (Fin r) (Fin r) ℂ, uᵀ * B * u.map (starRingEnd ℂ) = B → (uᵀ * A * u.map (starRingEnd ℂ)) i i = e) → ∃ t : ℝ, t ≠ 0 ∧ A = (t : ℂ) • B := by sorry
