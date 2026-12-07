-- Prove2me | Theorems.hex_36.hex_12.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_inner_eq
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.inner_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:09.859557+00:00
-- url     : https://prove2.me/theorems/36123172-8ea3-5ed7-bc21-36ed257d15dc
-- title:
--   Unramified Whittaker GL2: inner eq
-- statement:
--   The Unramified Whittaker GL2 construction uses the inner eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/Imports.lean#L13-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/Imports.lean#L13-L52

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_2c.hex_34.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_Imports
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

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.inner_eq (ψ : AddChar F Circle) (hψ : IsStd ψ) (y c : F) (hy : y ≠ 0) :
    ∫ x, (𝒪[F] : Set F).indicator (1 : F → ℂ) (y * (c + x)) * (ψ (-x) : ℂ) ∂selfDualMeasure ψ =
      (ψ c : ℂ) * (if ord y ≤ 0 then ((residueCard F : ℂ)) ^ (ord y) else 0) := by sorry
