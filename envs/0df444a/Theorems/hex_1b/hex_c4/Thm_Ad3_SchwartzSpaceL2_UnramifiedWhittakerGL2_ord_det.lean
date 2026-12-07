-- Prove2me | Theorems.hex_1b.hex_c4.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_ord_det
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.ord_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:33.763167+00:00
-- url     : https://prove2.me/theorems/1bc4a499-8a8a-5578-ad63-3f5d42b7fe61
-- title:
--   Unramified Whittaker GL2: ord det
-- statement:
--   The Unramified Whittaker GL2 construction uses the ord det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L24-L38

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

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.ord_det {u k : GL (Fin 2) F} (hu : u ∈ Iwasawa.unipotent F 2)
    (hk : k ∈ GLnLocal.integralGL F 2) (l : Fin 2 → ℤ) :
    ord ((GeneralLinearGroup.det (u * Iwasawa.torusPow F 2 l * k) : Fˣ) : F) = l 0 + l 1 := by sorry
