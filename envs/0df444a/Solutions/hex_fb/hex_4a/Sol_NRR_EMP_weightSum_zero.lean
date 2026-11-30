-- Prove2me | solution 1 for NRR.EMP.weightSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:55:58.918366+00:00
-- url     : https://prove2.me/submissions/d886aadc-6475-460d-b059-2ef7e4c76ecf

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
attribute [local simp] NRR.EMP.normalizeWeight_apply

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution :
    EMP.weightSum (fun _ : Fin n => 0) = 0 := by
  simp [weightSum]
end NRR.EMP
