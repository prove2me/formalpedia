-- Prove2me | Theorems.hex_3e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:22.954717+00:00
-- url     : https://prove2.me/theorems/3e54ee93-81d0-556a-955a-f2d3eec5beb5
-- title:
--   P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic is Multi Homog homog N 8a5ce68c9297: P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic is Multi Homog homog N 8a5ce68c9297
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic is Multi Homog homog N 8a5ce68c9297 construction uses the P2 M Ground Theory Heights  Heights Inter Block Ratio Algebraic is Multi Homog homog N 8a5ce68c9297 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockRatioAlg.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockRatioAlg.lean#L63-L77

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

theorem P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297 [DecidableEq K] (c : ∀ k, ι k) (N : ℕ) (f : MRing ι)
    (hN : f.totalDegree ≤ N) :
    IsMultiHomog (homogN c N f) (∑ p : Σ k, ι k, N • (Pi.single p.1 1 : K → ℕ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BlockRatioAlgebraic».«isMultiHomog_homogN» := P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297
