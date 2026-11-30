-- Prove2me | Theorems.hex_31.hex_e9.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TraceLipschitz_dot_vecMulVec
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.dot_vecMulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:17.33722+00:00
-- url     : https://prove2.me/theorems/31e9955b-d4b8-44b9-8594-c072b966cd01
-- title:
--   Trace Lipschitz: dot vec Mul Vec
-- statement:
--   The Trace Lipschitz construction uses the dot vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L31-L40

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.dot_vecMulVec {ι : Type*} [Fintype ι] (a z : ι → ℂ) :
    (star z ⬝ᵥ (vecMulVec a (star a) *ᵥ z)).re = ‖star z ⬝ᵥ a‖ ^ 2 := by sorry
