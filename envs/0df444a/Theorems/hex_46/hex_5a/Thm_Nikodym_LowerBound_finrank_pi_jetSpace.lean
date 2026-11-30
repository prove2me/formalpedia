-- Prove2me | Theorems.hex_46.hex_5a.Thm_Nikodym_LowerBound_finrank_pi_jetSpace
-- name    : Nikodym.LowerBound.finrank_pi_jetSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:34.007829+00:00
-- url     : https://prove2.me/theorems/465a1586-9e8f-57fa-9bf9-cf2edf357256
-- title:
--   Lower Bound: finrank pi jet Space
-- statement:
--   Blueprint G03: the dimension of the product of the grid jet spaces is the sum of the jet
--   dimensions.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L107-L110
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L107-L110

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)

theorem Nikodym.LowerBound.finrank_pi_jetSpace :
    Module.finrank K (∀ x : Fin d → F, JetSpace I (liftPt x) r) =
      ∑ x : Fin d → F, jetDim I (liftPt x) r := by sorry
