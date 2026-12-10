-- Prove2me | Theorems.hex_23.hex_49.Thm_GlobalTheory_CompanionTheory_DivMult_exists_factor
-- name    : GlobalTheory.CompanionTheory.DivMult.exists_factor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:26:05.737958+00:00
-- url     : https://prove2.me/theorems/2349d503-c7a4-502a-8332-95a74f871b1b
-- title:
--   Div Mult: exists factor
-- statement:
--   The Div Mult construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L11-L46

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_bc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatement
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_82.hex_77.Thm_Formalism_IndefR_Links_exists_factor
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_PlaceDiv_exists_factor
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_39.hex_33.Thm_GlobalTheory_SplitFrame_exists_factor
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_VacuumCharacter_exists_factor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric GlobalTheory.Cont
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivMult

theorem GlobalTheory.CompanionTheory.DivMult.exists_factor {A : ℂ → ℂ} (hA : Differentiable ℂ A) (hne : ∃ z, A z ≠ 0) (s₀ : ℂ) :
    ∃ (k : ℕ) (u : ℂ → ℂ) (r M : ℝ), 0 < r ∧ DifferentiableOn ℂ u (ball s₀ r) ∧ (∀ s ∈ ball s₀ r, u s ≠ 0) ∧
      (∀ s ∈ ball s₀ r, A s = (s - s₀) ^ k * u s) ∧ ∀ s ∈ ball s₀ r, ‖(u s)⁻¹‖ ≤ M := by sorry
