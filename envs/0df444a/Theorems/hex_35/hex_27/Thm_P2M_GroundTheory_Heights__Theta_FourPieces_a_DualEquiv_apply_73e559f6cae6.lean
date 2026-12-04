-- Prove2me | Theorems.hex_35.hex_27.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_a_DualEquiv_apply_73e559f6cae6
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_a_DualEquiv_apply_73e559f6cae6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:46.746403+00:00
-- url     : https://prove2.me/theorems/35276c4a-b122-5060-bc42-04e359f1a70f
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces a Dual Equiv apply 73e559f6cae6: P2 M Ground Theory Heights  Theta Four Pieces a Dual Equiv apply 73e559f6cae6
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces a Dual Equiv apply 73e559f6cae6 construction uses the P2 M Ground Theory Heights  Theta Four Pieces a Dual Equiv apply 73e559f6cae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L154-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L154-L155

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
variable {K W P₁ P₂ Q₁ Q₂ : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  {ω : LinearMap.BilinForm K W}
variable [FiniteDimensional K P₂] [FiniteDimensional K Q₂]

theorem P2M_GroundTheory_Heights__Theta_FourPieces_a_DualEquiv_apply_73e559f6cae6 (hω : ω.Nondegenerate) (F : FourPieces ω P₁ P₂ Q₁ Q₂) {ξ : K}
    (hξ : ξ ≠ 0) (q : Q₂) (p : P₂) : FourPieces.a₂DualEquiv hω F hξ q p = ξ * F.a₂ p q := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«a₂DualEquiv_apply» := P2M_GroundTheory_Heights__Theta_FourPieces_a_DualEquiv_apply_73e559f6cae6
