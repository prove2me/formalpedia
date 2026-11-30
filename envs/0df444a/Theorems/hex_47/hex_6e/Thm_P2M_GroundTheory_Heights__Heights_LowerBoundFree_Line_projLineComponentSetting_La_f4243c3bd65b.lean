-- Prove2me | Theorems.hex_47.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projLineComponentSetting_La_f4243c3bd65b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projLineComponentSetting_La_f4243c3bd65b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:16:14.354616+00:00
-- url     : https://prove2.me/theorems/476e483c-b9dd-5ca0-aa2a-8609832e515d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line proj Line Component Setting La f4243c3bd65b: P2 M Ground Theory Heights  Heights Lower Bound Free Line proj Line Component Setting La f4243c3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line proj Line Component Setting La f4243c3bd65b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line proj Line Component Setting La f4243c3bd65b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FlagIndices.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FlagIndices.lean#L149-L150

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_11.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices_InstFintypeFlIdx
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_08.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsZhangLowerX
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
variable {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projLineComponentSetting_La_f4243c3bd65b (B : ℕ) : (projLineComponentSetting II hII).La B = Real.log B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«projLineComponentSetting_La» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projLineComponentSetting_La_f4243c3bd65b
