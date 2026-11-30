-- Prove2me | Theorems.hex_3b.hex_03.Thm_Nikodym_LowerBound_exists_linear_form_notMem
-- name    : Nikodym.LowerBound.exists_linear_form_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:00:14.357168+00:00
-- url     : https://prove2.me/theorems/3b032d6c-1156-5aa5-adc0-d513ec4ad8a4
-- title:
--   Lower Bound: exists linear form not Mem
-- statement:
--   Blueprint A02.a: **a linear form outside finitely many ideals.** If none of the ideals `p i`
--   (finitely many) contains `𝔪ₙ`, there is a linear form outside all of them. The subspaces
--   `p i ∩ P_1` of the space `P_1` of linear forms are proper, and a finite union of proper subspaces
--   over an infinite field is not everything.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L216-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L216-L230

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.exists_linear_form_notMem [Infinite K] {ι : Type*} [Finite ι]
    (p : ι → Ideal (MvPolynomial (Fin n) K)) (hp : ∀ i, ¬ idealOfVars (Fin n) K ≤ p i) :
    ∃ y : MvPolynomial (Fin n) K, y.IsHomogeneous 1 ∧ ∀ i, y ∉ p i := by sorry
