-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.tg_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:59:49.872269+00:00
-- url     : https://prove2.me/submissions/f8a2b5a6-488c-405c-9a16-73e1adbb12f0

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound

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
theorem _root_.solution (ε : SignType) (i : Fin m) {c c' : Finset (Fin m → SignType)}
    (h1 : (c.filter fun e => e i = -ε) = c'.filter fun e => e i = -ε)
    (h2 : ¬ (c.filter fun e => e i = -ε).Nonempty →
      (c.filter fun e => e i = 0) = c'.filter fun e => e i = 0) : tg ε i c = tg ε i c' := by
  unfold tg
  by_cases h : (c.filter fun e => e i = -ε).Nonempty
  · rw [if_pos h, if_pos (h1 ▸ h), h1]
  · rw [if_neg h, if_neg (h1 ▸ h), h2 h]
end GlobalTheory.CompanionTheory.SignChain
