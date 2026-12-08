-- Prove2me | solution 3 for Nikodym.LowerBound.mem_restrictTotalDegree_iff_forall_support
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:37.535068+00:00
-- url     : https://prove2.me/submissions/7259f2fc-dc91-4525-b6bf-830202a3edf2

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
theorem solution {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ ∀ α ∈ f.support, α.degree ≤ t := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold restrictTotalDegree; try unfold f.support; try unfold degree; first | tauto | simp_all | grind | aesop)
