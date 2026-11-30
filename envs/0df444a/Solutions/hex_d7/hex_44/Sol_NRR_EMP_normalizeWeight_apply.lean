-- Prove2me | solution 1 for NRR.EMP.normalizeWeight_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:32:22.428219+00:00
-- url     : https://prove2.me/submissions/071c607a-932a-45e6-8ea1-a371cdcc936d

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution (w : Fin n → ℝ) (i : Fin n) :
    normalizeWeight w i = w i - EMP.weightMean w := rfl
end NRR.EMP
