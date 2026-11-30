-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.mul_left_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:15.103805+00:00
-- url     : https://prove2.me/submissions/131c199a-36da-4564-8d98-bdc00b5d0916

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
theorem _root_.solution {c : R} {P P' : Matrix (Fin d) (Fin d) R} (h : P * P' = c • 1)
    (X : Matrix (Fin d) (Fin d) R) : P * (P' * X) = c • X := by
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]
end GlobalTheory.FrobeniusDefect
