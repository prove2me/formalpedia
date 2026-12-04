-- Prove2me | Theorems.hex_21.hex_6a.Thm_GlobalTheory_Cusp_Model_exists_lintegral_compact_le
-- name    : GlobalTheory.Cusp.Model.exists_lintegral_compact_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:07.624694+00:00
-- url     : https://prove2.me/theorems/216aa2ee-49fb-581a-af04-e117c474c323
-- title:
--   Model: exists lintegral compact le
-- statement:
--   The Model construction uses the exists lintegral compact le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L16-L34

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Γ N : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}

theorem GlobalTheory.Cusp.Model.exists_lintegral_compact_le [μ.IsMulLeftInvariant] {C : Set G} (hC : IsCompact C) :
    ∃ m : ℕ, ∀ ψ : G → ℂ, LeftInv Γ ψ → Continuous ψ →
      ∫⁻ x in C, ‖ψ x‖ₑ ∂μ ≤ m * ∫⁻ q, ‖descend Γ ψ q‖ₑ ∂quotMeasure Γ μ := by sorry
