-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:37:40.715809+00:00
-- url     : https://prove2.me/submissions/0eeb41ce-619d-4821-803f-16eff50db0b4

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (i i' : ZMod n) (a b : ℕ) (h : i' = i + (a : ZMod n)) (v : V) :
    L.phiIt i' b (L.phiIt i a v) = L.phiIt i (a + b) v := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have e : i' + ((b + 1 : ℕ) : ZMod n) = i + ((a + b + 1 : ℕ) : ZMod n) := by
      subst h; push_cast; ring
    rw [phiIt_succ, ih, ← add_assoc, phiIt_succ, e]
end Formalism.ExponentWindows.E.S1
