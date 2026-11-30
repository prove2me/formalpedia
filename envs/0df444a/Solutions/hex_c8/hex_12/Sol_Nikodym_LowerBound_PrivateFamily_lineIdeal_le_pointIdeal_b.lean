-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:48:56.635486+00:00
-- url     : https://prove2.me/submissions/803a1e1a-0ff1-4a4d-96a2-7031260b1cbf

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_d5.hex_53.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal_self


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E) :
    P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b e)) :=
  lineIdeal_le_pointIdeal_self _ _
end Nikodym.LowerBound.PrivateFamily
