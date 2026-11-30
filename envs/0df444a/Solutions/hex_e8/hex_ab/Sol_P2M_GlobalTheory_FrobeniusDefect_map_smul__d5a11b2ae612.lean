-- Prove2me | solution 1 for P2M_GlobalTheory_FrobeniusDefect_map_smul__d5a11b2ae612
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:15:22.75805+00:00
-- url     : https://prove2.me/submissions/dc0ce55f-fa2c-4d02-81f2-6b94dcd4e39c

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
theorem _root_.solution (f : R →+* R) (c : R) (M : Matrix (Fin d) (Fin d) R) :
    (c • M).map f = f c • M.map f := by
  ext i j
  simp
end GlobalTheory.FrobeniusDefect
