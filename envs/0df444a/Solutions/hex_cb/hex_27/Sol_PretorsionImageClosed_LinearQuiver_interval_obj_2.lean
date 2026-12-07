-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.interval_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:52.920422+00:00
-- url     : https://prove2.me/submissions/20bd5c14-8d9e-463e-b206-9b6b70315b06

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
