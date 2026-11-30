-- Prove2me | Theorems.hex_19.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_glue_loc_rep
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_loc_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:24.280556+00:00
-- url     : https://prove2.me/theorems/19f28403-2e22-501b-8f2a-4eb8b3162a85
-- title:
--   Glue C2: glue loc rep
-- statement:
--   The Glue C2 construction uses the glue loc rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueC2Explicit.lean#L274-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueC2Explicit.lean#L274-L302

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_loc_rep [T2Space X] (B : FinHolAtlas e X) [Nonempty (Fin B.n)]
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (y₀ : X) (k₀ : Fin B.n) (hk₀ : y₀ ∈ chartBall B k₀ 1) :
    ∃ (W : Set X) (I : Finset (Fin B.n)), IsOpen W ∧ y₀ ∈ W ∧ W ⊆ chartBall B k₀ 1 ∧ k₀ ∈ I ∧
      (∀ j ∈ I, W ⊆ chartBall B j (5 / 4)) ∧
      ∀ (f η : Fin B.n → X → ℝ) (δ Mb : ℝ), 0 < δ → δ ≤ 1 →
        (∀ j, ∀ y ∈ chartBall B j 1, η j y = 0) → (∀ j, ∀ y ∉ chartBall B j (9 / 8), η j y = -1) →
        (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb) →
        (∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ) →
        ∀ y ∈ W, ReciprocityTheory.AnForm.A.regMax δ (fun j => glueArg B f η δ Mb j y) =
          ReciprocityTheory.AnForm.A.regMax δ (fun j =>
            if j ∈ I then f j y + 4 * δ * η j y else f k₀ y + 4 * δ * η k₀ y - δ) := by sorry
