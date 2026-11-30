-- Prove2me | Theorems.hex_45.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_map_mem_span_of_mem_span
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.map_mem_span_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:25.406843+00:00
-- url     : https://prove2.me/theorems/4524ea11-844d-59a2-a132-d28a7a342a00
-- title:
--   Pullback Sections: map mem span of mem span
-- statement:
--   The Pullback Sections construction uses the map mem span of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanGlue.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanGlue.lean#L17-L23

import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_ef.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {K : Type*} [Field K] {σ : K →+* ℂ} {C : Type*} [AddCommGroup C] [Module K C]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.map_mem_span_of_mem_span (j : C →ₛₗ[σ] W) (T : Set C) {x : C}
    (hx : x ∈ Submodule.span K T) : j x ∈ Submodule.span ℂ (j '' T) := by sorry
