-- Prove2me | Theorems.hex_3e.hex_26.Thm_GlobalTheory_map_restrict_subgroup_eq_smul_haar
-- name    : GlobalTheory.map_restrict_subgroup_eq_smul_haar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:27.047802+00:00
-- url     : https://prove2.me/theorems/3e26dcf4-5007-50c1-8c23-92520a2c9122
-- title:
--   Global Theory: map restrict subgroup eq smul haar
-- statement:
--   The Global Theory construction uses the map restrict subgroup eq smul haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MapRestrictSubgroupEqCommonSmulHaar.lean#L7-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MapRestrictSubgroupEqCommonSmulHaar.lean#L7-L62

import Mathlib
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MapRestrictSubgroupEqCommonSmulHaar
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

theorem GlobalTheory.map_restrict_subgroup_eq_smul_haar (G : Type) [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (hμ : μ H ≠ 0)
    (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (ν : Measure R) [ν.IsHaarMeasure] (ψ : G →* R) (hψ : Measurable ψ)
    (hs : ∀ t, ∃ h ∈ H, ψ h = t) (hf : ∀ t, ∃ W ∈ 𝓝 t, μ ((H : Set G) ∩ ψ ⁻¹' W) ≠ ⊤) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ (μ.restrict H).map ψ = κ • ν ∧ ν.IsMulRightInvariant := by sorry
