-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.sum_coordA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:43:54.285558+00:00
-- url     : https://prove2.me/submissions/2891eeb0-b701-471b-9ad0-3a11dd84980b

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution (b : Module.Basis (Fin r) O (Fin r → O)) (w : Fin r → PowerSeries O) :
    ∑ j, coordA b j w • cst (b j) = w := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordA, cst, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hi : ∀ i, ∑ j, C (b.repr (Pi.single i 1) j) * w i * C (b j k) =
      w i * C ((Pi.single i (1 : O) : Fin r → O) k) := by
    intro i
    have h := congrFun (b.sum_repr (Pi.single i 1)) k
    rw [← h]
    simp [Finset.sum_apply, map_sum, Finset.mul_sum, mul_comm, mul_left_comm]
  simp_rw [hi]
  simp [Pi.single_apply]
end Formalism.ExponentWindows.TwoDown
