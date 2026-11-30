-- Prove2me | Theorems.hex_3c.hex_d0.Thm_Nikodym_LowerBound_height_map_eq_ringKrullDim_of_isMaximal
-- name    : Nikodym.LowerBound.height_map_eq_ringKrullDim_of_isMaximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:23.897772+00:00
-- url     : https://prove2.me/theorems/3cd07a0b-22e8-5d69-b363-502d0fac2879
-- title:
--   Lower Bound: height map eq ring Krull Dim of is Maximal
-- statement:
--   Blueprint A01 (6): **closed points have full height.** For a maximal ideal `𝔪 ⊇ I` of the
--   polynomial ring, the height of `𝔪 / I` in `P ⧸ I` equals the dimension of `P ⧸ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L338-L345
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L338-L345

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

theorem Nikodym.LowerBound.height_map_eq_ringKrullDim_of_isMaximal {𝔪 : Ideal (MvPolynomial (Fin d) K)}
    (h𝔪 : 𝔪.IsMaximal) (hI : I ≤ 𝔪) :
    ((𝔪.map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by sorry
