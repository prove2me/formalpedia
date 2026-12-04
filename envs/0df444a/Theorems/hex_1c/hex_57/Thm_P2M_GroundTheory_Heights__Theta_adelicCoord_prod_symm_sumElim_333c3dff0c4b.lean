-- Prove2me | Theorems.hex_1c.hex_57.Thm_P2M_GroundTheory_Heights__Theta_adelicCoord_prod_symm_sumElim_333c3dff0c4b
-- name    : P2M_GroundTheory_Heights__Theta_adelicCoord_prod_symm_sumElim_333c3dff0c4b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:58.891321+00:00
-- url     : https://prove2.me/theorems/1c57525d-ded9-55a3-9dd0-234dac70dfc3
-- title:
--   P2 M Ground Theory Heights  Theta adelic Coord prod symm sum Elim 333c3dff0c4b: P2 M Ground Theory Heights  Theta adelic Coord prod symm sum Elim 333c3dff0c4b
-- statement:
--   The P2 M Ground Theory Heights  Theta adelic Coord prod symm sum Elim 333c3dff0c4b construction uses the P2 M Ground Theory Heights  Theta adelic Coord prod symm sum Elim 333c3dff0c4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L200-L207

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

theorem P2M_GroundTheory_Heights__Theta_adelicCoord_prod_symm_sumElim_333c3dff0c4b [FiniteDimensional K P₁] [FiniteDimensional K P₂] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b₁ : Basis ι K P₁) (b₂ : Basis κ K P₂) (a : ι → 𝔸[K]) (x : κ → 𝔸[K]) :
    (adelicCoord (b₁.prod b₂)).symm (Sum.elim a x) =
      (adelicProdEquiv K P₁ P₂).symm ((adelicCoord b₁).symm a, (adelicCoord b₂).symm x) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adelicCoord_prod_symm_sumElim» := P2M_GroundTheory_Heights__Theta_adelicCoord_prod_symm_sumElim_333c3dff0c4b
