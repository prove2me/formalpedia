-- Prove2me | Theorems.hex_24.hex_70.Thm_GlobalTheory_GaugeProd_prod_le_right
-- name    : GlobalTheory.GaugeProd.prod_le_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:37:15.075074+00:00
-- url     : https://prove2.me/theorems/247012d0-d2bf-4b0f-9b02-3c520cf3f6dd
-- title:
--   Gauge Prod: prod le right
-- statement:
--   The Gauge Prod construction uses the prod le right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoOfSqueeze.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoOfSqueeze.lean#L14-L30

import Mathlib
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.GaugeProd
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

theorem GlobalTheory.GaugeProd.prod_le_right (ν : Measure X) (μ : Measure Y) (lam : Measure Z) [SFinite μ] [SFinite lam]
    {f : X → ℝ} {g : Y → ℝ} {h : Z → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (h0 : ∀ x, 0 ≤ f x) (b : ℝ≥0) {δ : ℝ} (H : ∀ s ≤ δ, μ {y | g y ≤ s} ≤ b * lam {z | h z ≤ s})
    {t : ℝ} (ht : t ≤ δ) :
    ν.prod μ {z | f z.1 + g z.2 ≤ t} ≤ b * ν.prod lam {z | f z.1 + h z.2 ≤ t} := by sorry
