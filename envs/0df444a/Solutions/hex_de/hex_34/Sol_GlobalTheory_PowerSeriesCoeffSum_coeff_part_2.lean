-- Prove2me | solution 2 for GlobalTheory.PowerSeriesCoeffSum.coeff_part
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:56.937426+00:00
-- url     : https://prove2.me/submissions/4ab2378c-35be-412a-bc0d-ef8e7b8d8aa9

import Mathlib
import Definitions.hex_a0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoeffXMulPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesCoeffSum
open MvPowerSeries Finsupp
variable {O : Type} [CommRing O] {a : ℕ}
theorem solution (f : MvPowerSeries (Fin a) O) (i : Fin a) (e : Fin a →₀ ℕ) :
    coeff e (part f i) = if (∀ j < i, e j = 0) then coeff (e + single i 1) f else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
