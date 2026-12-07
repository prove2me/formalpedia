-- Prove2me | solution 2 for Nikodym.LowerBound.mem_restrictTotalDegree_iff_forall_support
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:08.221744+00:00
-- url     : https://prove2.me/submissions/0e44a5cc-3b76-478c-99ac-a878bd51906a

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
theorem solution {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ ∀ α ∈ f.support, α.degree ≤ t := by 
  first | exact Iff.rfl | rfl | simp
