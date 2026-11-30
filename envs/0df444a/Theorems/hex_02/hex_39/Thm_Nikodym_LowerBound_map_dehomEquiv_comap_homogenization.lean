-- Prove2me | Theorems.hex_02.hex_39.Thm_Nikodym_LowerBound_map_dehomEquiv_comap_homogenization
-- name    : Nikodym.LowerBound.map_dehomEquiv_comap_homogenization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:14.844683+00:00
-- url     : https://prove2.me/theorems/0239152e-9485-51a4-a6bf-6fe574d370e7
-- title:
--   Lower Bound: map dehom Equiv comap homogenization
-- statement:
--   Blueprint A05: under `dehomEquiv t : P̂_t ≃ P_{≤t}`, the degree-`t` piece `Iʰ ⊓ P̂_t` (as a
--   subspace of `P̂_t`) corresponds to `I ⊓ P_{≤t}` (as a subspace of `P_{≤t}`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L326-L334
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L326-L334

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

theorem Nikodym.LowerBound.map_dehomEquiv_comap_homogenization (t : ℕ) :
    (((homogenization I).restrictScalars K).comap
        (homogeneousSubmodule (Fin (d + 1)) K t).subtype).map (dehomEquiv t).toLinearMap =
      (I.restrictScalars K).comap (restrictTotalDegree (Fin d) K t).subtype := by sorry
