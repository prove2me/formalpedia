-- Prove2me | Theorems.hex_2c.hex_2f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_LipschitzAlgebraNorm_exT
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.exT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:03.744974+00:00
-- url     : https://prove2.me/theorems/2c2f7898-ab15-44bb-993d-8685999c84ad
-- title:
--   Lipschitz Algebra Norm: ex T
-- statement:
--   The Lipschitz Algebra Norm construction uses the ex T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/DiagForm.lean#L9-L33

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.exT {N : ℕ} (h : Matrix (Fin N) (Fin N) ℂ) (hh : h.PosDef) :
    ∃ T : Matrix (Fin N) (Fin N) ℂ, Tᴴ * h * T = 1 := by sorry
