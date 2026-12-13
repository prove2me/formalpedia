-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.992839+00:00
-- url     : https://prove2.me/submissions/75a31529-c65f-48cc-839b-25364f9ab266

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
    (z : Word F (Sum A B)) (a : A) :
    swapWord z (Sum.inr a) = z (Sum.inl a) := by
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
  | (try unfold swapWord; try unfold Sum.inr; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
