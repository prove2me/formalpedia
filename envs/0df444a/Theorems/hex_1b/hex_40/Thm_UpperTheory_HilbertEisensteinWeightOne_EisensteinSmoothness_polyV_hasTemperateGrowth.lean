-- Prove2me | Theorems.hex_1b.hex_40.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_polyV_hasTemperateGrowth
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.polyV_hasTemperateGrowth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:09:08.03849+00:00
-- url     : https://prove2.me/theorems/1b408a3b-1084-522d-9ad0-e010641d044c
-- title:
--   Eisenstein Smoothness: poly V has Temperate Growth
-- statement:
--   The Eisenstein Smoothness construction uses the poly V has Temperate Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L55-L70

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.polyV_hasTemperateGrowth : (polyV F).HasTemperateGrowth := by sorry
