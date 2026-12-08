-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.vK_unitOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:38.606913+00:00
-- url     : https://prove2.me/submissions/548fb02b-7629-4292-958b-4973e8290c5a

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution (x : multOf p K) : vK p K (unitOf p K x) = vOn p K x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold unitOf; try unfold vOn; first | rfl | ring | abel | norm_num | simp_all | grind)
