-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_pow_sup_pow_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:58.239329+00:00
-- url     : https://prove2.me/submissions/8c2638a2-23ad-4f33-aebd-4062423a4d1a

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_13.hex_02.Thm_Nikodym_LowerBound_pointIdeal_sup_eq_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x y : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (hxy : x ≠ y) (r s : ℕ) :
    pointIdeal x ^ r ⊔ pointIdeal y ^ s = ⊤ :=
  Ideal.pow_sup_pow_eq_top (pointIdeal_sup_eq_top hxy)
end Nikodym.LowerBound
