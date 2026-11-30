-- Prove2me | Theorems.hex_31.hex_c1.Thm_Nikodym_LowerBound_eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt
-- name    : Nikodym.LowerBound.eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:05:26.637084+00:00
-- url     : https://prove2.me/theorems/31c156e7-42cf-5038-bc0f-8862416ceed7
-- title:
--   Lower Bound: eq zero of mem point Ideal pow of total Degree lt
-- statement:
--   Node A08 (step 5): **a polynomial of total degree `< m` lying in `𝔪ₐ ^ m` is zero**: after
--   translating the point `a` to the origin, all monomials of an element of `𝔪₀ ^ m` have degree
--   `≥ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L170-L191
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L170-L191

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}

theorem Nikodym.LowerBound.eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt {a : Fin k → K} {m : ℕ}
    {g : MvPolynomial (Fin k) K} (hg : g ∈ pointIdeal a ^ m) (hdeg : g.totalDegree < m) :
    g = 0 := by sorry
