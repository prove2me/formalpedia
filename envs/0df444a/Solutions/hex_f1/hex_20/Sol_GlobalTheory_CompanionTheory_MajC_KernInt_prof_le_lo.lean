-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.KernInt.prof_le_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:51.546998+00:00
-- url     : https://prove2.me/submissions/bf15fada-44ac-4cd0-847c-b5f19301b291

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt
namespace GlobalTheory.CompanionTheory.MajC.KernInt
theorem _root_.solution {s T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    prof s T r ≤ r ^ (s - 1) * T ^ (-s) := by
  unfold prof
  have h1 : r * (r ^ 2)⁻¹ = r⁻¹ := by field_simp
  have h2 : r ^ (s - 1) * T ^ (-s) = r⁻¹ * (r / T) ^ s := by
    rw [Real.rpow_sub_one hr.ne', Real.div_rpow hr.le hT.le, Real.rpow_neg hT.le]
    field_simp
  rw [← mul_assoc, h1, h2]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.2 hr.le)
end GlobalTheory.CompanionTheory.MajC.KernInt
