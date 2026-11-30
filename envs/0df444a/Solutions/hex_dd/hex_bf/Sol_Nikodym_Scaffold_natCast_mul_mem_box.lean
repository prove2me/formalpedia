-- Prove2me | solution 1 for Nikodym.Scaffold.natCast_mul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:00.073164+00:00
-- url     : https://prove2.me/submissions/3305d30c-e947-476b-a16a-2a4f7939ee2b

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_53.hex_20.Thm_Nikodym_Scaffold_nsmul_mem_box

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) :
    (n : R) * x ∈ box σ (n * T) := by
  have := nsmul_mem_box hx n
  rwa [nsmul_eq_mul] at this
end Nikodym.Scaffold
