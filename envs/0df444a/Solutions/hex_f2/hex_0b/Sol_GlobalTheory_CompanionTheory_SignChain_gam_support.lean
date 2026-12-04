-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.gam_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:52:53.099524+00:00
-- url     : https://prove2.me/submissions/54ac4869-d62a-4e85-8280-21b10b878964

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_02.hex_c4.Thm_GlobalTheory_CompanionTheory_SignChain_gam_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution : ∀ m : ℕ, ∀ (y : (Fin m → SignType) → ℝ) (M : ℝ) a, (∀ e, |y e| ≤ M) →
    gam y a ≠ 0 → ∀ i, |a i| ≤ 2 * M := by
  intro m y M a hy h i
  by_contra hi'
  exact h (gam_eq_zero y M a hy i (not_le.mp hi'))
end GlobalTheory.CompanionTheory.SignChain
