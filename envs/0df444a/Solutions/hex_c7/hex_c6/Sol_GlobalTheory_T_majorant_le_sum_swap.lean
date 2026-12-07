-- Prove2me | solution 1 for GlobalTheory.T.majorant_le_sum_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:48.194259+00:00
-- url     : https://prove2.me/submissions/4c107b0a-faf4-49de-a574-766d24b1ff81

import Mathlib
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_61.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwapStatement
import Theorems.hex_aa.hex_e9.Thm_GlobalTheory_CompanionTheory_MajC_hm_le_gm_add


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
theorem _root_.solution : ∀ (ε β : ℝ) (m N : ℕ), 0 < ε → 0 < β → 2 * ε ≤ m → 2 * m ≤ N → ∀ h : M22, hm ε N β h ≤ gm ε β m h + gm ε β m (swp h) := by
  first | exact @GlobalTheory.CompanionTheory.MajC.hm_le_gm_add | exact GlobalTheory.CompanionTheory.MajC.hm_le_gm_add | (intros; apply GlobalTheory.CompanionTheory.MajC.hm_le_gm_add <;> assumption)
end _root_.GlobalTheory.T
