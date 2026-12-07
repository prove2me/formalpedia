-- Prove2me | Theorems.hex_11.hex_a4.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_indicator_integers_eq
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.indicator_integers_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:54.758538+00:00
-- url     : https://prove2.me/theorems/11a4f943-8aac-5b43-8b5b-499e9fa2b9e2
-- title:
--   Unramified Whittaker GL2: indicator integers eq
-- statement:
--   The Unramified Whittaker GL2 construction uses the indicator integers eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L41-L47

import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq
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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.indicator_integers_eq {y : F} (hy : y ≠ 0) :
    (𝒪[F] : Set F).indicator (1 : F → ℂ) y = if 0 ≤ ord y then 1 else 0 := by sorry
