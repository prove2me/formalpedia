-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.KernInt.measurable_prof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:54.27257+00:00
-- url     : https://prove2.me/submissions/57fbe316-0c2d-427a-94c2-1356f30d6df8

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
theorem _root_.solution (s T : ℝ) : Measurable (prof s T) := by
  unfold prof
  fun_prop
end GlobalTheory.CompanionTheory.MajC.KernInt
