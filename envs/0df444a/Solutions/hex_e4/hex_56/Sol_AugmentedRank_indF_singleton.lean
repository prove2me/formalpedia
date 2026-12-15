-- Prove2me | solution 1 for AugmentedRank.indF_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.928247+00:00
-- url     : https://prove2.me/submissions/02fa4a3c-dc4b-41dd-b754-5d14871c15d5

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

section
open Finset MvPolynomial Pointwise

namespace AugmentedRank

variable {n : ℕ} {K : Type*} [Field K]

@[simp] lemma coe_indF (e : Finset (Fin n)) : ⇑(indF e) = ind e := by simp [indF]

end AugmentedRank
end

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]
theorem solution (i : Fin n) : indF {i} = Finsupp.single i 1 := by
  ext j; simp [ind, Finsupp.single_apply, eq_comm]
