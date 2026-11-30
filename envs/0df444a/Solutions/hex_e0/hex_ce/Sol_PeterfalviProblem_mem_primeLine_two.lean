-- Prove2me | solution 1 for PeterfalviProblem.mem_primeLine_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:03.03252+00:00
-- url     : https://prove2.me/submissions/85666693-6fe0-439d-bb08-a16ce6f076c9

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_e4.hex_78.Thm_PeterfalviProblem_sigmaSL2_inl
import Theorems.hex_09.hex_2e.Thm_PeterfalviProblem_sigmaSL2_inr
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
theorem _root_.solution {g : normOneFrobeniusGroup 2 q} (hg : g ∈ primeLine 2 q) :
    g = 1 ∨ g = primeLineGenerator 2 q := by
  obtain ⟨z, hz, rfl⟩ := hg
  obtain ⟨c, hc⟩ : ∃ c : ZMod 2, algebraMap (ZMod 2) (GaloisField 2 q) c = z.toAdd := by
    simpa using hz
  have hc2 : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  rcases hc2 c with rfl | rfl
  · left
    rw [show z = 1 by rw [← ofAdd_toAdd z, ← hc, map_zero, ofAdd_zero], map_one]
  · right
    rw [show z = Multiplicative.ofAdd 1 by rw [← ofAdd_toAdd z, ← hc, map_one]]
    rfl
end PeterfalviProblem
