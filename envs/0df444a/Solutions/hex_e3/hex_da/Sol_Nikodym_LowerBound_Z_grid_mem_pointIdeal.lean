-- Prove2me | solution 1 for Nikodym.LowerBound.Z_grid_mem_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:20.717453+00:00
-- url     : https://prove2.me/submissions/c385cc2f-0fcd-402a-950e-19141c98a018

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_c8.hex_ae.Thm_Nikodym_LowerBound_gridPoly_eval

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
variable {F}
variable {K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → F) (i : Fin d) :
    Z (fun _ ↦ gridPoly F K) i ∈ pointIdeal (fun i ↦ algebraMap F K (x i)) := by
  rw [mem_pointIdeal, Z, ← coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply,
    aeval_X, Polynomial.coe_aeval_eq_eval]
  exact gridPoly_eval K (x i)
end Nikodym.LowerBound
