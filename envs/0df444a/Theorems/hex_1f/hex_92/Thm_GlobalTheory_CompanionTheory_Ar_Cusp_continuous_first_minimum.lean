-- Prove2me | Theorems.hex_1f.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_continuous_first_minimum
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.continuous_first_minimum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:54.530151+00:00
-- url     : https://prove2.me/theorems/1f925fed-67b0-47e9-8c8d-ebcb7b0e7d44
-- title:
--   Cusp: continuous first minimum
-- statement:
--   The Cusp construction uses the continuous first minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousFirstMinimumFamily.lean#L148-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousFirstMinimumFamily.lean#L148-L194

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_5b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousFirstMinimumFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Cusp.FirstMin

theorem GlobalTheory.CompanionTheory.Ar.Cusp.continuous_first_minimum : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (X : Type) [TopologicalSpace X] (R : X → RiemLat E g Λ), (∀ v, Continuous fun x => (R x).P v) → (Continuous fun x => (R x).Hm) → Continuous fun x => (R x).lam1 := by sorry
