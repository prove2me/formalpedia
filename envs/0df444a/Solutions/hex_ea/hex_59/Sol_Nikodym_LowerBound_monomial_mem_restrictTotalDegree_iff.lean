-- Prove2me | solution 1 for Nikodym.LowerBound.monomial_mem_restrictTotalDegree_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:58.955522+00:00
-- url     : https://prove2.me/submissions/248e9cb0-7955-4a7f-89c5-f8d445837378

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {α : Fin d →₀ ℕ} {a : K} (ha : a ≠ 0) :
    (monomial α a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t ↔ α.degree ≤ t := by
  rw [mem_restrictTotalDegree_iff, totalDegree_monomial α ha]
  rfl
end Nikodym.LowerBound
