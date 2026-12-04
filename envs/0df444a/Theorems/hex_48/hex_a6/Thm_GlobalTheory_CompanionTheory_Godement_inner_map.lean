-- Prove2me | Theorems.hex_48.hex_a6.Thm_GlobalTheory_CompanionTheory_Godement_inner_map
-- name    : GlobalTheory.CompanionTheory.Godement.inner_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:34:41.654811+00:00
-- url     : https://prove2.me/theorems/48a6980c-77c7-582d-83fb-f00da0634902
-- title:
--   Godement: inner map
-- statement:
--   The Godement construction uses the inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqIntegralSmulLe.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqIntegralSmulLe.lean#L13-L15

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_9a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Godement
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem GlobalTheory.CompanionTheory.Godement.inner_map {ρ : Γ → (B →L[ℂ] B)} (hU : IsU ρ) (g : Γ) (x y : B) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
