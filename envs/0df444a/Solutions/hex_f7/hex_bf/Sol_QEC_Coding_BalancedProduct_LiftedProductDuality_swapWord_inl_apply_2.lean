-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.90905+00:00
-- url     : https://prove2.me/submissions/35e7c08b-a4b9-447b-a08e-e4b5f5d1039c

import Mathlib
import Definitions.hex_d0.hex_14.Def_QEC_Coding_ChainComplex_Cohomology
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LiftedProductDuality
open QEC.Coding
universe u v
theorem solution {F A B : Type*}
    (z : Word F (Sum A B)) (b : B) :
    swapWord z (Sum.inl b) = z (Sum.inr b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapWord; try unfold Sum.inl; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
