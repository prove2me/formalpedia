-- Prove2me | Theorems.hex_1f.hex_ca.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_characteristic_function_integral_apply
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.characteristic_function_integral_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:45.100867+00:00
-- url     : https://prove2.me/theorems/1fca8902-d5de-5dfb-a7fe-f9b7f67df748
-- title:
--   Unramified Whittaker GL2: characteristic function integral apply
-- statement:
--   The Unramified Whittaker GL2 construction uses the characteristic function integral apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L18-L21

import Definitions.hex_2c.hex_34.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_Imports
import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant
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

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.characteristic_function_integral_apply (v : Fin 2 → F) :
    phi0 F v = (𝒪[F] : Set F).indicator 1 (v 0) * (𝒪[F] : Set F).indicator 1 (v 1) := by sorry
