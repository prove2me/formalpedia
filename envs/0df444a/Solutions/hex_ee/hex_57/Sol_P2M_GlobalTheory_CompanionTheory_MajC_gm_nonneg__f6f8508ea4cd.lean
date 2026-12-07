-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_MajC_gm_nonneg__f6f8508ea4cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:31.509669+00:00
-- url     : https://prove2.me/submissions/06d5e53f-2cc7-472c-965c-147a9abfd3f6

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Theorems.hex_44.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_MajC_kern_nonneg__89c51144025c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
namespace GlobalTheory.CompanionTheory.MajC
theorem _root_.solution (ε β : ℝ) (m : ℕ) (hβ : 0 < β) (h : M22) : 0 ≤ gm ε β m h := by
  unfold gm
  split_ifs with hc
  · have h1 : 0 ≤ β ^ (-ε) := Real.rpow_nonneg hβ.le _
    have h2 : 0 ≤ ‖h 0 0‖ ^ (-4 + ε) := Real.rpow_nonneg (norm_nonneg _) _
    have h3 := kern_nonneg' ε β hβ (h 1 1 - h 1 0 / h 0 0 * h 0 1)
    positivity
  · exact le_rfl
end GlobalTheory.CompanionTheory.MajC
