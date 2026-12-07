-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DInt2.WMaj.sq_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:46.762556+00:00
-- url     : https://prove2.me/submissions/f1c578b3-510d-4c61-9b7b-6d093b00ac1f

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
namespace GlobalTheory.CompanionTheory.DInt2.WMaj
theorem _root_.solution (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ Real.exp (Real.pi * u) := by
  have hp := Real.pi_gt_three
  have hx : 0 ≤ Real.pi * u := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 3 * u ≤ Real.pi * u := by nlinarith
  have h3 : 9 * u ^ 2 ≤ (Real.pi * u) ^ 2 := by nlinarith [mul_nonneg hu hu]
  nlinarith [mul_nonneg hu hu]
end GlobalTheory.CompanionTheory.DInt2.WMaj
