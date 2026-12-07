-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.WMaj.sq_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:58:47.37969+00:00
-- url     : https://prove2.me/submissions/4d1d2f76-7683-498b-8103-47c53edc69f2

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj
theorem solution (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ Real.exp (Real.pi * u) := by 
  calc (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := by
        gcongr
        linarith [Real.add_one_le_exp u]
    _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (Real.pi * u) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
