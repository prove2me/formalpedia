-- Prove2me | Theorems.hex_07.hex_93.Thm_Nikodym_LowerBound_map_restrictionSpace_gridJetsLinearMap_eq_top
-- name    : Nikodym.LowerBound.map_restrictionSpace_gridJetsLinearMap_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:31.943128+00:00
-- url     : https://prove2.me/theorems/0793baa9-e824-4d55-aa1d-402c26b0e130
-- title:
--   Lower Bound: map restriction Space grid Jets Linear Map eq top
-- statement:
--   Blueprint G03, packaged: the restriction map `V_I(U) → ∏_{x ∈ F^d} Q_{I, ι x}(r)` is
--   surjective, where `U = q (r - 1) + d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L97-L103
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L97-L103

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
variable (F)

theorem Nikodym.LowerBound.map_restrictionSpace_gridJetsLinearMap_eq_top :
    (restrictionSpace I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1))).map
      (gridJetsLinearMap (F := F) I r) = ⊤ := by sorry
