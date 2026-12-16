-- Prove2me | solution 1 for ProductObservables.jordanProduct_comm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:24:16.025601+00:00
-- url     : https://prove2.me/submissions/800a0ea3-2c06-4acc-999c-60652ced879e

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B : Matrix n n ℂ) :
    jordanProduct A B = jordanProduct B A := by
  unfold jordanProduct
  rw [add_comm]
end ProductObservables
