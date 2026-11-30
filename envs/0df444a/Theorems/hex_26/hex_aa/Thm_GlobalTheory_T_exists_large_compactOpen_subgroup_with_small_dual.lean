-- Prove2me | Theorems.hex_26.hex_aa.Thm_GlobalTheory_T_exists_large_compactOpen_subgroup_with_small_dual
-- name    : GlobalTheory.T.exists_large_compactOpen_subgroup_with_small_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T20:37:05.931806+00:00
-- url     : https://prove2.me/theorems/26aa9070-fa84-4082-9886-d0ea035a2727
-- title:
--   T: exists large compact Open subgroup with small dual
-- statement:
--   The T construction uses the exists large compact Open subgroup with small dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLargeCompactOpenSubgroupWithSmallDualStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLargeCompactOpenSubgroupWithSmallDualStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargeCompactOpenSubgroupWithSmallDual
import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargeCompactOpenSubgroupWithSmallDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_large_compactOpen_subgroup_with_small_dual : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.Kˣ) (μ : Measure A.L) (ω : A.K → ℂ), Hyp A ψ x μ ω → ∀ C : Set A.L, IsCompact C → ∀ V ∈ 𝓝 (0 : A.L), ∃ Λ : AddSubgroup A.L, IsOpen (Λ : Set A.L) ∧ IsCompact (Λ : Set A.L) ∧ C ⊆ Λ ∧ {y : A.L | ∀ w ∈ (Λ : Set A.L), A.kerL ψ x w y = 1} ⊆ Λ ∧ {y : A.L | ∀ w ∈ (Λ : Set A.L), A.kerL ψ x w y = 1} ⊆ V := by sorry
