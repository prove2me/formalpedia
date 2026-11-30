-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.smul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:34.71459+00:00
-- url     : https://prove2.me/submissions/cbbe1520-5ed0-4f0a-a91f-f3b24fcd39ad

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.FrobeniusDefect
theorem _root_.solution {c : R} (hc : ∀ x : R, c * x = 0 → x = 0)
    {M N : Matrix (Fin d) (Fin d) R} (h : c • M = c • N) : M = N := by
  ext i j
  have := congrArg (fun P => P i j) h
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact sub_eq_zero.mp (hc _ (by rw [mul_sub, this, sub_self]))
end GlobalTheory.FrobeniusDefect
