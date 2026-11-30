-- Prove2me | Theorems.hex_16.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_algebraMap_int_injective_ba24ede998f1
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_algebraMap_int_injective_ba24ede998f1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:15.302018+00:00
-- url     : https://prove2.me/theorems/161393e5-cb7b-54b1-86ce-0a7d9fa9ad61
-- title:
--   P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic algebra Map int injective ba24ede998f1: P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic algebra Map int injective ba24ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic algebra Map int injective ba24ede998f1 construction uses the P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic algebra Map int injective ba24ede998f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockRatioAlg.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockRatioAlg.lean#L40-L48

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_algebraMap_int_injective_ba24ede998f1 (y : (Σ k, ι k) → Ω) (h : IsHorizontal (mCoordIdeal y)) :
    Function.Injective (algebraMap ℤ Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BlockRatioAlgebraic».«algebraMap_int_injective» := P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_algebraMap_int_injective_ba24ede998f1
