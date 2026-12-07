-- Prove2me | Theorems.hex_41.hex_f6.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_sqrt_half
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.sqrt_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:04.282959+00:00
-- url     : https://prove2.me/theorems/41f6066f-434d-57a4-81a2-28c1e78f8a07
-- title:
--   Unramified Whittaker GL2: sqrt half
-- statement:
--   The Unramified Whittaker GL2 construction uses the sqrt half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SqrtHalf.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SqrtHalf.lean#L12-L24

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_35.hex_b9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SumIccTelescope
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq
import Definitions.hex_83.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SqrtHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.sqrt_half (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) :
    ((((residueCard F : ℝ≥0) ^ (-n) : ℝ≥0) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Spherical.sqrtQ F ^ (-n) := by sorry
