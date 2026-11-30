-- Prove2me | Theorems.hex_0d.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_tail_split
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.conv_tail_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:38.738528+00:00
-- url     : https://prove2.me/theorems/0d861def-8434-573e-b865-7db2eda6443c
-- title:
--   Giv: conv tail split
-- statement:
--   The Giv construction uses the conv tail split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceStatementHolds.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceStatementHolds.lean#L16-L58

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.conv_tail_split : ∀ {X : Type} [MeasurableSpace X] {l : Filter ℝ} (μT : ℝ → Measure X) (μ : Measure X) (gT : ℝ → X → ℝ) (g : X → ℝ) (E : ℝ → Set X) (b : ℝ → ℝ), Tendsto b atTop (𝓝 0) → (∀ R, MeasurableSet (E R)) → AEStronglyMeasurable g μ → (∀ᶠ t in l, AEStronglyMeasurable (gT t) (μT t)) → (∀ᶠ R in atTop, IntegrableOn g (E R) μ ∧ ∫⁻ y in (E R)ᶜ, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal (b R) ∧ (∀ᶠ t in l, IntegrableOn (gT t) (E R) (μT t) ∧ ∫⁻ y in (E R)ᶜ, ‖gT t y‖ₑ ∂μT t ≤ ENNReal.ofReal (b R)) ∧ Tendsto (fun t => ∫ y in E R, gT t y ∂μT t) l (𝓝 (∫ y in E R, g y ∂μ))) → Integrable g μ ∧ (∀ᶠ t in l, Integrable (gT t) (μT t)) ∧ Tendsto (fun t => ∫ y, gT t y ∂μT t) l (𝓝 (∫ y, g y ∂μ)) := by sorry
