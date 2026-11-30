-- Prove2me | solution 1 for Nikodym.Scaffold.box_intCast_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:07:20.272138+00:00
-- url     : https://prove2.me/submissions/5483b27f-6949-447a-b0fa-04b27db70e2b

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) (z : ℤ) :
    ∀ i, |σ i (z • x)| ≤ |z| * T :=
  fun i ↦ by
    rw [map_zsmul, zsmul_eq_mul, abs_mul, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
end Nikodym.Scaffold
