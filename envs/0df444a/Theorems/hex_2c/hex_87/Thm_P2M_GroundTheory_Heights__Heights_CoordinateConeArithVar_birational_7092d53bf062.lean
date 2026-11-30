-- Prove2me | Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
-- name    : P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:17:32.256491+00:00
-- url     : https://prove2.me/theorems/2c87ed25-82e2-55d9-8ed7-38c5fbba3034
-- title:
--   P2 M Ground Theory Heights  Heights Coordinate Cone Arith Var birational 7092d53bf062: P2 M Ground Theory Heights  Heights Coordinate Cone Arith Var birational 7092d53bf062
-- statement:
--   The P2 M Ground Theory Heights  Heights Coordinate Cone Arith Var birational 7092d53bf062 construction uses the P2 M Ground Theory Heights  Heights Coordinate Cone Arith Var birational 7092d53bf062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PCoordConeArithVar.lean#L250-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PCoordConeArithVar.lean#L250-L257

import Mathlib
import Definitions.hex_03.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassHeight
import Definitions.hex_5b.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsIntDim
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062 [CharZero Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    Birational (ratioPtL y c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CoordinateConeArithVar».«birational» := P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
