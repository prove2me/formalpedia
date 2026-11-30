-- Prove2me | solution 1 for PeterfalviProblem.sigmaSL2_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:32.948588+00:00
-- url     : https://prove2.me/submissions/eace6f3a-e678-4f59-83d1-1c2b21aaae8e

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_ff.hex_85.Thm_PeterfalviProblem_SL2_upper_mul_torus_eq_one_iff
import Theorems.hex_e4.hex_78.Thm_PeterfalviProblem_sigmaSL2_inl
import Theorems.hex_09.hex_2e.Thm_PeterfalviProblem_sigmaSL2_inr
import Theorems.hex_7b.hex_92.Thm_PeterfalviProblem_sigmaSL2_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.sigmaSL2_inl
attribute [local simp] PeterfalviProblem.sigmaSL2_inr

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution (hq : q ≠ 0) : Function.Injective (sigmaSL2 q hq) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rw [sigmaSL2_apply] at hg
  obtain ⟨ha, hu⟩ := (SL2.upper_mul_torus_eq_one_iff _ _).mp hg
  have hright : g.right = 1 := by
    refine Subtype.ext (Units.ext ?_)
    have hval := sqrtHom_val_mul_val q hq (g.right : (GaloisField 2 q)ˣ)
    rw [hu] at hval
    simpa using hval.symm
  have hleft : g.left = 1 := by
    refine Multiplicative.toAdd.injective ?_
    simpa using ha
  exact SemidirectProduct.ext hleft hright
end PeterfalviProblem
