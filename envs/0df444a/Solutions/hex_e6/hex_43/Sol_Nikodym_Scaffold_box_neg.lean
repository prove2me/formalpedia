-- Prove2me | solution 1 for Nikodym.Scaffold.box_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:29.830004+00:00
-- url     : https://prove2.me/submissions/17903a4a-73f0-4ad3-9684-9938eea2cfef

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : x ∈ box σ T) : -x ∈ box σ T :=
  fun i ↦ by rw [map_neg, abs_neg]; exact hx i
end Nikodym.Scaffold
