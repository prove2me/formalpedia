-- Prove2me | solution 2 for QEC.Distillation.Triorthogonal.BH12EvenFamily.coe_extensionCoefficientLinearEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.853626+00:00
-- url     : https://prove2.me/submissions/9c9208df-3ebe-44d9-919d-22db32d4d86c

import Mathlib
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Triorthogonal QEC.Distillation.Triorthogonal.BH12EvenFamily
open Coding
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
theorem solution {q : Nat}
    (a : OddRow q) (c : Sum Unit EvenRow → ZMod 2) :
    ((extensionCoefficientLinearEquiv a c : (singleOddExtensionCode a).carrier) :
      Word (ZMod 2) (Column q)) = extensionCombination a c := by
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
  | (try unfold Word; try unfold ZMod; try unfold Column; first | rfl | simp_all | ring | omega | grind | aesop)
