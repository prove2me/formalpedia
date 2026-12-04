-- Prove2me | Theorems.hex_31.hex_b5.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__adelicCoord_symm_fa4e8fb561eb
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__adelicCoord_symm_fa4e8fb561eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:21.771277+00:00
-- url     : https://prove2.me/theorems/31b5207b-d3af-5b4a-8bf3-9d10beb9acfc
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  adelic Coord symm fa4e8fb561eb: P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  adelic Coord symm fa4e8fb561eb
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  adelic Coord symm fa4e8fb561eb construction uses the P2 M Ground Theory Heights  Theta Four Pieces adelic Pairing  adelic Coord symm fa4e8fb561eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L179-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L179-L198

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
variable {K W P₁ P₂ Q₁ Q₂ : Type*} [Field K] [NumberField K] [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  {ω : LinearMap.BilinForm K W}

theorem P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__adelicCoord_symm_fa4e8fb561eb [FiniteDimensional K P₂] [FiniteDimensional K Q₂]
    (hω : ω.Nondegenerate) (F : FourPieces ω P₁ P₂ Q₁ Q₂) {ξ : K} (hξ : ξ ≠ 0)
    (x y : Fin (finrank K P₂) → 𝔸[K]) :
    F.adelicPairing₂ ((adelicCoord (Module.finBasis K P₂)).symm x)
        ((adelicCoord (FourPieces.a₂PairedBasis hω F hξ)).symm y) =
      algebraMap K 𝔸[K] ξ⁻¹ * ∑ i, x i * y i := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«adelicPairing₂_adelicCoord_symm» := P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__adelicCoord_symm_fa4e8fb561eb
