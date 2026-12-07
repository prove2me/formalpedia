-- Prove2me | solution 2 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.mz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:36.779676+00:00
-- url     : https://prove2.me/submissions/2d553814-6cb1-460f-9674-ec3d2d34980c

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ) (i j : ι) :
    mz U i j = (U i j : ℝ) := by 
  rfl
