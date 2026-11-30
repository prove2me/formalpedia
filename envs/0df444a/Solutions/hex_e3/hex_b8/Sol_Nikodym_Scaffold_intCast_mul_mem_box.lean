-- Prove2me | solution 1 for Nikodym.Scaffold.intCast_mul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:49.198967+00:00
-- url     : https://prove2.me/submissions/f9f58088-b699-447a-89ae-cd9fad57b8e7

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_cb.hex_07.Thm_Nikodym_Scaffold_zsmul_mem_box

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) :
    (z : R) * x ∈ box σ (|z| * T) := by
  have := zsmul_mem_box hx z
  rwa [zsmul_eq_mul] at this
end Nikodym.Scaffold
