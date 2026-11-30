-- Prove2me | solution 1 for Komlos.tvDist_push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:47:31.934873+00:00
-- url     : https://prove2.me/submissions/4dab6111-a195-4b79-ab5a-41a297ba5d7c

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Theorems.hex_b3.hex_b3.Thm_Komlos_push_sub

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution (P Q : E →₀ ℝ) : tvDist (push e he P) (push e he Q) = tvDist P Q := by
  rw [tvDist, ← push_sub, sum_push, tvDist]
end Komlos
