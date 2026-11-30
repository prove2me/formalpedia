-- Prove2me | Theorems.hex_23.hex_1c.Thm_Nikodym_LowerBound_quotDim_sup_span_singleton_lt
-- name    : Nikodym.LowerBound.quotDim_sup_span_singleton_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:04.269409+00:00
-- url     : https://prove2.me/theorems/231cacf2-8712-5c99-b95c-1e3fe691f21e
-- title:
--   Lower Bound: quot Dim sup span singleton lt
-- statement:
--   Blueprint A02.d: **a linear form avoiding the minimal primes other than `𝔪ₙ` drops the
--   dimension.** Every prime `q ⊇ J + (y)` contains a minimal prime `p` of `J`; either `p = 𝔪ₙ = q`
--   (dimension `0`), or `y ∉ p`, so `p < q` and `quotDim q < quotDim p ≤ quotDim J`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L256-L279
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L256-L279

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.quotDim_sup_span_singleton_lt {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hpos : 1 ≤ quotDim J)
    {y : MvPolynomial (Fin n) K} (hy1 : y.IsHomogeneous 1)
    (hy : ∀ p ∈ J.minimalPrimes, p ≠ idealOfVars (Fin n) K → y ∉ p) :
    quotDim (J ⊔ Ideal.span {y}) < quotDim J := by sorry
