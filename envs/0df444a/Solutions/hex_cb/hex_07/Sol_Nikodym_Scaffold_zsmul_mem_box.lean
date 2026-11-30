-- Prove2me | solution 1 for Nikodym.Scaffold.zsmul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:48:29.547593+00:00
-- url     : https://prove2.me/submissions/a3880994-00b5-42fd-a348-032d3c57ae9e

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem solution {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) : z • x ∈ box σ (|z| * T) := by
  intro i
  have h := hx i
  rw [map_zsmul, zsmul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _) |>.trans_eq (by push_cast; ring)
