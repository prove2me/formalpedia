-- Prove2me | solution 1 for BN.IsTotallyNonneg.det_submatrix_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:33:09.254407+00:00
-- url     : https://prove2.me/submissions/4556ce52-a072-4cac-a486-f3eec481423e

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_af.hex_38.Thm_BN_strictMono_of_monotone_injective
import Theorems.hex_4c.hex_fa.Thm_BN_det_submatrix_eq_zero_of_not_injective

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution {A : Matrix m n ℝ}
    (hA : IsTotallyNonneg A) {k : ℕ} {I : Fin k → m} {J : Fin k → n}
    (hI : Monotone I) (hJ : Monotone J) : 0 ≤ (A.submatrix I J).det := by
  by_cases hIinj : Injective I
  · by_cases hJinj : Injective J
    · exact hA k I J (strictMono_of_monotone_injective hI hIinj)
        (strictMono_of_monotone_injective hJ hJinj)
    · simp [det_submatrix_eq_zero_of_not_injective A (Or.inr hJinj)]
  · simp [det_submatrix_eq_zero_of_not_injective A (Or.inl hIinj)]
end IsTotallyNonneg
end BN
