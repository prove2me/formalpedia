-- Prove2me | Theorems.hex_47.hex_06.Thm_GlobalTheory_CompanionTheory_GGPS_rho_le_of_ratio_le
-- name    : GlobalTheory.CompanionTheory.GGPS.rho_le_of_ratio_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:46.659727+00:00
-- url     : https://prove2.me/theorems/4706eef1-3e89-5422-925c-03b31afb2c72
-- title:
--   GGPS: rho le of ratio le
-- statement:
--   The GGPS construction uses the rho le of ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L136-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L136-L158

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.GGPS.rho_le_of_ratio_le {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hprod : ∏ i, ρ i = 1) {R : ℝ}
    (hR1 : 1 ≤ R) (hR : ∀ i j : Fin n, ρ i / ρ j ≤ R) (i : Fin n) : ρ i ≤ R ∧ (ρ i)⁻¹ ≤ R := by sorry
