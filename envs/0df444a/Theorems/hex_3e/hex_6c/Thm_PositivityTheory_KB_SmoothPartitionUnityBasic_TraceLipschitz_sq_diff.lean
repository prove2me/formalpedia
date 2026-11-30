-- Prove2me | Theorems.hex_3e.hex_6c.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TraceLipschitz_sq_diff
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.sq_diff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:25.036329+00:00
-- url     : https://prove2.me/theorems/3e6cc0aa-5b68-4ef8-a185-d3063151fe0a
-- title:
--   Trace Lipschitz: sq diff
-- statement:
--   The Trace Lipschitz construction uses the sq diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DotVecMulVec.lean#L69-L88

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.sq_diff {ck ch : ℂ} {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h1 : ‖ck - ch‖ ^ 2 ≤ 4 * δ ^ 2 * a * b) (h2 : ‖ch‖ ^ 2 ≤ a * b) :
    |‖ck‖ ^ 2 - ‖ch‖ ^ 2| ≤ 5 * δ * (a * b) := by sorry
