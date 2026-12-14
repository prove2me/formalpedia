-- Prove2me | solution 1 for FourCubes.Minimum.line_degree_loses_third_slot
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:48:26.102948+00:00
-- url     : https://prove2.me/submissions/f025f52a-5cd6-426b-88ef-614d2ed5733c

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent

set_option autoImplicit false


section

namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]

















/-- In a product of the line multidegree, the U-degree-zero factor must
use a slot outside the line. The U-linear factor loses that slot as well
as the two line slots. -/
theorem _root_.solution {i j : Fin 6}
    (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) :
    linearWeight i = 0 ∧ linearWeight j = 0 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ linearWeight k = 0 := by
  have hi := hweight i
  have hj := hweight j
  simp at hi hj
  obtain ⟨k, hk⟩ := hpositive
  have hki : k ≠ i := by
    rintro rfl
    omega
  have hkj : k ≠ j := by
    rintro rfl
    omega
  have hkWeight := hweight k
  simp [hki, hkj] at hkWeight
  exact ⟨by omega, by omega, k, hki, hkj, by omega⟩

end FourCubes.Minimum

end
