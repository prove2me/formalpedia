-- Prove2me | Theorems.hex_21.hex_57.Thm_Nikodym_LowerBound_homogenization_le_comap
-- name    : Nikodym.LowerBound.homogenization_le_comap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:33:39.346674+00:00
-- url     : https://prove2.me/theorems/215706a3-c662-515c-9e6c-23613d07f6b4
-- title:
--   Lower Bound: homogenization le comap
-- statement:
--   Blueprint A05: `Iʰ ≤ dehom⁻¹(I)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L250-L251
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L250-L251

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))

theorem Nikodym.LowerBound.homogenization_le_comap : homogenization I ≤ I.comap dehom := by sorry
