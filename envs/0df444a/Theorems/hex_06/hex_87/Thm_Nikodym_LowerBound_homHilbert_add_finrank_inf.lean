-- Prove2me | Theorems.hex_06.hex_87.Thm_Nikodym_LowerBound_homHilbert_add_finrank_inf
-- name    : Nikodym.LowerBound.homHilbert_add_finrank_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:11.159138+00:00
-- url     : https://prove2.me/theorems/0687729b-4b30-5d07-91e9-8e49d4aa297b
-- title:
--   Lower Bound: hom Hilbert add finrank inf
-- statement:
--   Blueprint B01 (rank–nullity): `homHilbert J t + dim_K J_t = dim_K P_t`, with
--   `J_t = J ⊓ P_t` as a subspace of `P`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L116-L119
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L116-L119

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]

theorem Nikodym.LowerBound.homHilbert_add_finrank_inf (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    homHilbert J t + finrank K ↥(J.restrictScalars K ⊓ homogeneousSubmodule σ K t) =
      finrank K (homogeneousSubmodule σ K t) := by sorry
