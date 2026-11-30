-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:46:09.446504+00:00
-- url     : https://prove2.me/submissions/d9f15322-35d0-421f-a4d6-4df979c2813d

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_7c.hex_78.Thm_Formalism_ExponentWindows_E_S1_back_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {i : ZMod n} (hi : i - (j : ZMod n) ∉ Cu.cuts) :
    Efun Cu L j R i = L.φ i (Efun Cu L j R (i - 1)) := by
  unfold Efun
  have e : i - 1 - (j : ZMod n) = i - j - 1 := by ring
  rw [e, back_succ Cu hi]
  generalize back Cu (i - j - 1) = b
  have a : i - (j : ZMod n) - ((b + 1 : ℕ) : ZMod n) = i - j - 1 - b := by push_cast; ring
  rw [a, phiIt_succ]
  have a' : i - (j : ZMod n) - 1 - b + j + ((b + 1 : ℕ) : ZMod n) = i := by push_cast; ring
  rw [a']
end Formalism.ExponentWindows.E.S1
