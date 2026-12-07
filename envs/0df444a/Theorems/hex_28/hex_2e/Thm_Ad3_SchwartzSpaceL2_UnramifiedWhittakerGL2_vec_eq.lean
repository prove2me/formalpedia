-- Prove2me | Theorems.hex_28.hex_2e.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_vec_eq
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.vec_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:36.902481+00:00
-- url     : https://prove2.me/theorems/282ee7d1-73f1-5146-9a5d-c7f4665cd5f8
-- title:
--   Unramified Whittaker GL2: vec eq
-- statement:
--   The Unramified Whittaker GL2 construction uses the vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacteristicFunctionIntegralInvariant.lean#L45-L58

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

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.vec_eq {u k : GL (Fin 2) F} (hu : u ∈ Iwasawa.unipotent F 2)
    (hk : k ∈ GLnLocal.integralGL F 2) (l : Fin 2 → ℤ) (h x : F) :
    phi0 F (![h, h * x] ᵥ* ((u * Iwasawa.torusPow F 2 l * k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      (𝒪[F] : Set F).indicator 1 (h * (GLnLocal.uniformizer F : F) ^ (l 0)) *
        (𝒪[F] : Set F).indicator 1 ((h * (GLnLocal.uniformizer F : F) ^ (l 1)) *
          ((u : Matrix (Fin 2) (Fin 2) F) 0 1 + x)) := by sorry
