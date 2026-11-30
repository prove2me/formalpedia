-- Prove2me | Theorems.hex_42.hex_ed.Thm_P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9
-- name    : P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:05:27.535545+00:00
-- url     : https://prove2.me/theorems/42ed083f-9668-4e2b-82e3-8e10fcf7a373
-- title:
--   P2 M Nikodym Lower Bound Algebra Interface eq line Ideal of quot Dim eq one  8c686075aee9: P2 M Nikodym Lower Bound Algebra Interface eq line Ideal of quot Dim eq one  8c686075aee9
-- statement:
--   Blueprint C08: the last field of `AlgebraInterface` holds unconditionally.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L329-L334
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L329-L334

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)

theorem P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9 :
    ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → quotDim I = 1 → ∀ b v : Fin d → K,
      v ≠ 0 → I ≤ lineIdeal b v → I = lineIdeal b v := by sorry

alias «Nikodym».«LowerBound».«AlgebraInterface».«eq_lineIdeal_of_quotDim_eq_one'» := P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9
