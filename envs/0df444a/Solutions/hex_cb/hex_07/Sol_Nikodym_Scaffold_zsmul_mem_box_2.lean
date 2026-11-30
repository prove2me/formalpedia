-- Prove2me | solution 2 for Nikodym.Scaffold.zsmul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:15:18.943515+00:00
-- url     : https://prove2.me/submissions/7e1ee83f-9647-4df4-8fdc-337571b407c0

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_f5.hex_88.Thm_Nikodym_Scaffold_box_intCast_smul

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) : z • x ∈ box σ (|z| * T) :=
  box_intCast_smul hx z
end Nikodym.Scaffold
