-- Prove2me | solution 1 for GlobalTheory.T.lintegral_kernel_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:48.290821+00:00
-- url     : https://prove2.me/submissions/a340de3f-c592-4e88-abb1-7dba1d3e4802

import Mathlib
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_52.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBoundStatement
import Theorems.hex_4e.hex_8f.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_kern_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ s : ℝ, 0 < s → ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern s T₀ z) ≤ ENNReal.ofReal K := by
  first | exact @GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_kern_le | exact GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_kern_le | (intros; apply GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_kern_le <;> assumption)
end _root_.GlobalTheory.T
