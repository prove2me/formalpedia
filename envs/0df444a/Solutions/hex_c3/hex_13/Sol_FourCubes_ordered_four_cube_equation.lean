-- Prove2me | solution 1 for FourCubes.ordered_four_cube_equation
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:34:16.946946+00:00
-- url     : https://prove2.me/submissions/641efbf0-db33-4494-8e1d-dc71a92f3e5d

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered
import Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm
import Theorems.hex_f2.hex_a7.Thm_FourCubes_formula_cubeSum
import Theorems.hex_42.hex_9d.Thm_FourCubes_ordered_solution_preimage

set_option autoImplicit false


/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}







private theorem cubeSum_rotate [CommRing R] (q : Quadruple R) :
    q.rotate.cubeSum = q.cubeSum := by
  simp only [rotate, cubeSum]
  ring







end Quadruple



section Formula

variable {R : Type*} [CommRing R]


























































end Formula





















end FourCubes

open FourCubes

theorem solution (x : Quadruple ℤ) :
    x.cubeSum=0 ↔ ∃ P : Parameters ℤ,
      formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by
  refine ⟨ordered_solution_preimage x, ?_⟩
  rintro ⟨P,h | h | h⟩ <;> rw [← h] <;>
    simp only [Quadruple.cubeSum_rotate,formula_cubeSum]
