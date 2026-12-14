-- Prove2me | solution 1 for FourCubes.Minimum.linear_intersection_missing_slot
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:36:12.792032+00:00
-- url     : https://prove2.me/submissions/3f1f1389-5b19-418d-bfc2-960165a79a8b

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Theorems.hex_01.hex_71.Thm_FourCubes_Minimum_missing_slot_forces_vanishing

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial








/-- Apply the missing-slot test to a homogeneous linear expression in the
fraction field that also comes from the original polynomial ring. -/
theorem _root_.solution {K F : Type*} [Field K] [Field F]
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) /
        includePoly (∏ j : Fin 6, X (.inl j))) :
    bCoeff i = 0 := by
  let denominator : MvPolynomial TestVariable K := ∏ j : Fin 6, X (.inl j)
  have hnonzero : includePoly denominator ≠ 0 := by
    apply (map_ne_zero_iff includePoly hinj).mpr
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  have hcross : regular * denominator =
      (∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff := by
    apply hinj
    rw [map_mul]
    exact (eq_div_iff hnonzero).mp hregular
  apply missing_slot_forces_vanishing zCoeff bCoeff weight i hi
  rw [← hcross]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
    (fun j : Fin 6 => (X (.inl j) : MvPolynomial TestVariable K)) (Finset.mem_univ i)) _






















































end FourCubes.Minimum

end
