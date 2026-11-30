-- Prove2me | Theorems.hex_3f.hex_60.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:14.591544+00:00
-- url     : https://prove2.me/theorems/3f60cdb8-20df-5f06-b925-c9df536fca02
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Horizontal C mul first not mem a0273aca89ef: P2 M Ground Theory Heights  Heights Stacked Graph Horizontal C mul first not mem a0273aca89ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Horizontal C mul first not mem a0273aca89ef construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Horizontal C mul first not mem a0273aca89ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L99-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphHorizontal.lean#L99-L117

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef {P : Ideal (MRing (dualBlocks T))} {a : T → ℤ} (ha : ∀ t, a t ≠ 0)
    {W : Ideal (MRing (stackedBlocks T))} (hW : W.IsPrime) (hhor : IsHorizontal W)
    (hΓ : graphIdeal P (linForm (stackedDiag a)) ≤ W) {j l : T} (hj : graphFirst j ∉ W)
    (hl : graphSecond l ∉ W) : C (a l) * graphFirst l ∉ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphHorizontal».«C_mul_first_not_mem» := P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef
