-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:53.641119+00:00
-- url     : https://prove2.me/submissions/f2d0f405-06f7-43be-8bec-02a2d98f5115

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
theorem _root_.solution {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ∫⁻ r in Ioc (0 : ℝ) T, ENNReal.ofReal (r ^ (s - 1) * T ^ (-s)) = ENNReal.ofReal (1 / s) := by
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (s - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI : IntegrableOn (fun r : ℝ => r ^ (s - 1) * T ^ (-s)) (Ioc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hint).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hI ?_]
  · congr 1
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith))]
    have h1 : s - 1 + 1 = s := by ring
    have hp : T ^ s ≠ 0 := (Real.rpow_pos_of_pos hT s).ne'
    rw [h1, Real.zero_rpow hs.ne', sub_zero, Real.rpow_neg hT.le]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hT.le _)
end GlobalTheory.CompanionTheory.MajC.KernInt
