-- Prove2me | solution 1 for MohP3.Gen.key_zA_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:24:14.757775+00:00
-- url     : https://prove2.me/submissions/5ff31628-8425-452c-957e-1c09555b1aef

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)
namespace MohP3.Gen
theorem _root_.solution :
    (18 : A) * (z * hh x y z 4) =
      (∑ j, qzA y 4 j * hh x y z j) + ∑ j, wzA x y z 4 j * ff x y z j := by
  simp only [hh, ff, qzA, wzA, qzD, wzD, f1, f2, f3, f4, Fin.sum_univ_eight,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, zero_add]
  ring
end MohP3.Gen
