-- Prove2me | Theorems.hex_05.hex_6a.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_unif_zpow_ne_zero
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unif_zpow_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:51.049728+00:00
-- url     : https://prove2.me/theorems/056af824-a06d-5093-864f-6f63774d004f
-- title:
--   Unramified Whittaker GL2: unif zpow ne zero
-- statement:
--   The Unramified Whittaker GL2 construction uses the unif zpow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L19-L21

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

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unif_zpow_ne_zero (n : ℤ) : (GLnLocal.uniformizer F : F) ^ n ≠ 0 := by sorry
