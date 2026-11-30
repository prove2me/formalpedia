-- Prove2me | solution 1 for Nikodym.MultiQuad.inv_mem_radSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:47.575896+00:00
-- url     : https://prove2.me/submissions/e3a6bc5f-9d9e-425d-9386-f5af2d3408be

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_bc.hex_a0.Thm_Nikodym_MultiQuad_isAlgebraic_of_mem_radSpan

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) : x⁻¹ ∈ radSpan s :=
  Subalgebra.inv_mem_of_algebraic (A := radSubalgebra s) (x := ⟨x, hx⟩)
    (isAlgebraic_of_mem_radSpan hx)
end Nikodym.MultiQuad
