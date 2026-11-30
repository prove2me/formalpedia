-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:58:44.785804+00:00
-- url     : https://prove2.me/submissions/734e2414-1d7f-4d3b-abaa-6d2fa9a2605f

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
theorem _root_.solution {M : ℕ}
    (h2 : ∀ i, ∀ v ∈ sm (X ^ M) (L.N (i - 1)), L.φ i v ∈ sm (X ^ M) (L.N i))
    (i i' : ZMod n) (k : ℕ) (h : i' = i + (k : ZMod n)) {v : V} (hv : v ∈ sm (X ^ M) (L.N i)) :
    L.phiIt i k v ∈ sm (X ^ M) (L.N i') := by
  induction k generalizing i' with
  | zero => subst h; simpa [Lat.phiIt] using hv
  | succ k ih =>
    subst h
    rw [phiIt_succ]
    apply h2
    apply ih
    push_cast; ring
end Formalism.ExponentWindows.E.S1
