-- Prove2me | Theorems.hex_46.hex_21.Thm_GlobalTheory_lattice_zeta_sq_bound
-- name    : GlobalTheory.lattice_zeta_sq_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:18.581371+00:00
-- url     : https://prove2.me/theorems/46212b73-cc1b-40bd-a12d-334cfbdf4937
-- title:
--   Global Theory: lattice zeta sq bound
-- statement:
--   The Global Theory construction uses the lattice zeta sq bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L44-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L44-L87

import Mathlib
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneSubSumLeProdOneSubRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.lattice_zeta_sq_bound : ∀ (q : ℝ) (r : ℕ) (σ : ℝ), 2 ≤ q → (r : ℝ) + 5 / 2 ≤ σ →
    (∏ i ∈ Finset.range r, (1 - q ^ ((i : ℝ) - σ))⁻¹) ^ 2 - 1 < 1 ∧
    (∏ i ∈ Finset.range r, (1 - q ^ ((i : ℝ) - σ))⁻¹) ^ 2 - 1 ≤ 16 * q ^ (-(3 : ℝ)) := by sorry
