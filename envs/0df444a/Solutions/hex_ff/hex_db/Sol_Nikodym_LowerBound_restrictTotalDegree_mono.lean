-- Prove2me | solution 1 for Nikodym.LowerBound.restrictTotalDegree_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:44:56.014992+00:00
-- url     : https://prove2.me/submissions/bf730b36-3955-4efa-ae75-e34f54357942

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {s t : ℕ} (h : s ≤ t) :
    restrictTotalDegree (Fin d) K s ≤ restrictTotalDegree (Fin d) K t := fun _ hf ↦
  mem_restrictTotalDegree_iff.mpr ((mem_restrictTotalDegree_iff.mp hf).trans h)
end Nikodym.LowerBound
