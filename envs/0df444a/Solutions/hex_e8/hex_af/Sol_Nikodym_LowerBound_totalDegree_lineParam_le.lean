-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_lineParam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:04:00.613147+00:00
-- url     : https://prove2.me/submissions/8a6cdf01-a3c7-4a68-b27b-b722dfccb4c6

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (i : Fin d) : (lineParam b v i).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_X i).le
  · rw [totalDegree_C]
    exact Nat.zero_le _
end Nikodym.LowerBound
