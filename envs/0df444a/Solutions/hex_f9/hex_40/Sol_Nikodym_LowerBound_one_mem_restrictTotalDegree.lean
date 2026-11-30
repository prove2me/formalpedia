-- Prove2me | solution 1 for Nikodym.LowerBound.one_mem_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:56.618193+00:00
-- url     : https://prove2.me/submissions/66b69930-f2f2-4509-84bf-09207206e2be

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_37.hex_2e.Thm_Nikodym_LowerBound_C_mem_restrictTotalDegree

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    (1 : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by
  simpa using C_mem_restrictTotalDegree (K := K) (d := d) t 1
end Nikodym.LowerBound
