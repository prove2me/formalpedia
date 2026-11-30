-- Prove2me | Theorems.hex_13.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Metric_smoothOn_comp_compatChart__7f991f43734c
-- name    : P2M_GlobalTheory_CompanionTheory_Metric_smoothOn_comp_compatChart__7f991f43734c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:22.668806+00:00
-- url     : https://prove2.me/theorems/138235c1-a353-40a1-93ac-68720ecea612
-- title:
--   P2 M Global Theory Companion Theory Metric smooth On comp compat Chart  7f991f43734c: P2 M Global Theory Companion Theory Metric smooth On comp compat Chart  7f991f43734c
-- statement:
--   The P2 M Global Theory Companion Theory Metric smooth On comp compat Chart  7f991f43734c construction uses the P2 M Global Theory Companion Theory Metric smooth On comp compat Chart  7f991f43734c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnOfChartComposition.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnOfChartComposition.lean#L23-L24

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric

theorem P2M_GlobalTheory_CompanionTheory_Metric_smoothOn_comp_compatChart__7f991f43734c : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (O : Set (Fin e → ℂ)) (G : (Fin e → ℂ) → ℝ), IsCompatChart A ψ → IsOpen O → O ⊆ ψ.target → ContDiffOn ℝ ∞ G O → A.SmoothOn (ψ.source ∩ ψ ⁻¹' O) (G ∘ ψ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Metric».«smoothOn_comp_compatChart'» := P2M_GlobalTheory_CompanionTheory_Metric_smoothOn_comp_compatChart__7f991f43734c
