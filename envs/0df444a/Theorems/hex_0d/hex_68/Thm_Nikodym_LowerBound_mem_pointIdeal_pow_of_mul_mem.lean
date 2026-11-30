-- Prove2me | Theorems.hex_0d.hex_68.Thm_Nikodym_LowerBound_mem_pointIdeal_pow_of_mul_mem
-- name    : Nikodym.LowerBound.mem_pointIdeal_pow_of_mul_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:05:36.656049+00:00
-- url     : https://prove2.me/theorems/0d68b5f4-e677-5f44-ab31-1b5abaddb710
-- title:
--   Lower Bound: mem point Ideal pow of mul mem
-- statement:
--   Node A08 (step 4): **`𝔪ₐ ^ m` is `𝔪ₐ`-primary**: if `x * y ∈ 𝔪ₐ ^ m` and `y ∉ 𝔪ₐ`, then
--   `x ∈ 𝔪ₐ ^ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L195-L204
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L195-L204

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

theorem Nikodym.LowerBound.mem_pointIdeal_pow_of_mul_mem {a : Fin k → K} {m : ℕ} (hm : m ≠ 0)
    {x y : MvPolynomial (Fin k) K} (hxy : x * y ∈ pointIdeal a ^ m) (hy : y ∉ pointIdeal a) :
    x ∈ pointIdeal a ^ m := by sorry
