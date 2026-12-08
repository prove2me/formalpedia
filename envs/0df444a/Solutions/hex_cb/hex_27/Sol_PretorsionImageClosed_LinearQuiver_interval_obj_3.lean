-- Prove2me | solution 3 for PretorsionImageClosed.LinearQuiver.interval_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:39.599264+00:00
-- url     : https://prove2.me/submissions/7a39645b-5d9a-4aa7-8f50-2baa306d7cd5

module
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Definitions.hex_f5.hex_5d.Def_PretorsionImageClosed_Modules_FiniteModules
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Definitions.hex_93.hex_d3.Def_PretorsionImageClosed_LinearQuiver_Interval
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable (k : Type u) [Field k]
variable {n : ℕ}
theorem solution (a d i : Fin n) :
    (interval k a d).obj i = FGModuleCat.of k (intervalSpace k a d i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold interval; try unfold obj; try unfold FGModuleCat.of; first | rfl | omega | ring | norm_num | simp_all | grind)
