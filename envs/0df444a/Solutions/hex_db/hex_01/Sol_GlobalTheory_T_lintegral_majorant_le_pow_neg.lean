-- Prove2me | solution 1 for GlobalTheory.T.lintegral_majorant_le_pow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:36.478705+00:00
-- url     : https://prove2.me/submissions/eaf50114-920c-4335-84c0-c7cf5471d00d

import Mathlib
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_fd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNegStatement
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_CompanionTheory_MajGm_gm_integral_le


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
theorem _root_.solution : ∀ (ε K : ℝ) (m : ℕ), 0 < ε → 0 ≤ K → (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern ε T₀ z) ≤ ENNReal.ofReal K) → 3 ≤ m → 2 * ε ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → ∫⁻ h : M22, ENNReal.ofReal (gm ε β m h) ≤ ENNReal.ofReal (C * β ^ (-ε)) := by
  first | exact @GlobalTheory.CompanionTheory.MajGm.gm_integral_le | exact GlobalTheory.CompanionTheory.MajGm.gm_integral_le | (intros; apply GlobalTheory.CompanionTheory.MajGm.gm_integral_le <;> assumption)
end _root_.GlobalTheory.T
