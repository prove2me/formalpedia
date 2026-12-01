-- Prove2me | solution 1 for Panoptic.den_una_anotacion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:08.02978+00:00
-- url     : https://prove2.me/submissions/09b1df5a-18e9-4c80-a9cf-3474111e7286

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho

set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]
namespace Panoptic
theorem _root_.solution (tp m a : ℕ) (h1 : tp ≤ m) (h2 : tp ≤ a) :
    den tp (m - tp) (a - tp) = ((m : ℝ) + a) / 2 := by
  unfold den
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  ring
end Panoptic
