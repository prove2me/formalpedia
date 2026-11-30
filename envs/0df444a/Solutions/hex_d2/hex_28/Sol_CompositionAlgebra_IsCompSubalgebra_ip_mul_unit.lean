-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.ip_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:41.650029+00:00
-- url     : https://prove2.me/submissions/7424b19f-365c-43f2-a807-eeb566452852

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Theorems.hex_d2.hex_08.Thm_CompositionAlgebra_ip_mul_adj_left


set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
omit [Nontrivial C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) : ip (a * u) b = 0 := by
  rw [ip_mul_adj_left]
  exact hu _ (hA.mul_mem (hA.cstar_mem ha) hb)
end CompositionAlgebra.IsCompSubalgebra
