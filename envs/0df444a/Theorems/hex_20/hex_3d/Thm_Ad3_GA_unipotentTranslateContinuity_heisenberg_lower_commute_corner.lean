-- Prove2me | Theorems.hex_20.hex_3d.Thm_Ad3_GA_unipotentTranslateContinuity_heisenberg_lower_commute_corner
-- name    : Ad3.GA.unipotentTranslateContinuity.heisenberg_lower_commute_corner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:57.175539+00:00
-- url     : https://prove2.me/theorems/203de36f-8048-55e4-be90-1a09dce344a5
-- title:
--   unipotent Translate Continuity: heisenberg lower commute corner
-- statement:
--   The unipotent Translate Continuity construction uses the heisenberg lower commute corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L191-L196

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem Ad3.GA.unipotentTranslateContinuity.heisenberg_lower_commute_corner (c x t s : 𝔸[ℚ]) :
    lowM c * uni 0 x (t + s) = uni 0 0 s * (lowM c * uni 0 x t) := by sorry
