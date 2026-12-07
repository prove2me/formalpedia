-- Prove2me | solution 2 for QECCertificates.sum_mul_ite_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:15.143375+00:00
-- url     : https://prove2.me/submissions/3ce82c8c-53b3-4ec8-b351-52061f5cffeb

module
public import Definitions.hex_16.hex_ed.Def_LeanPool_QECCertificates_GF2_RowReduce
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (u : Vec n) (a : Fin n) :
    ∑ i, u i * (if i = a then (1 : ZMod 2) else 0) = u a := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
