-- Prove2me | Theorems.hex_2a.hex_24.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_linV_apply
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.linV_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:08:19.159855+00:00
-- url     : https://prove2.me/theorems/2a24148f-26f1-53c4-8c63-33523657151e
-- title:
--   Eisenstein Smoothness: lin V apply
-- statement:
--   The Eisenstein Smoothness construction uses the lin V apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L49-L51

import Mathlib
import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PolyVHasTemperateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped SchwartzMap ContDiff
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.linV_apply (v : InfinitePlace F) (y : Fin 2 → UpperTheory.V.TR.Rinf F) :
    linV F v y = ((y 0 v : ℝ) : ℂ) + Complex.I * ((y 1 v : ℝ) : ℂ) := by sorry
