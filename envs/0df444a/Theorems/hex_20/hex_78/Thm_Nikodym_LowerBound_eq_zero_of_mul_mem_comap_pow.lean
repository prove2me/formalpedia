-- Prove2me | Theorems.hex_20.hex_78.Thm_Nikodym_LowerBound_eq_zero_of_mul_mem_comap_pow
-- name    : Nikodym.LowerBound.eq_zero_of_mul_mem_comap_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:09:18.55582+00:00
-- url     : https://prove2.me/theorems/20783050-894c-5c35-b484-3264c4816b7c
-- title:
--   Lower Bound: eq zero of mul mem comap pow
-- statement:
--   Node A08 (steps 4–5): **the vanishing of the norm.** Let `s` be a form of degree `t * Δ` in
--   `k + 1` variables, `0 < Δ`, and `c` with `dehom c ∉ 𝔪ₐ`. If `(c * c) ^ Δ * s` lies in the `Δ`-th
--   power of `𝔮 := dehom⁻¹ (𝔪ₐ ^ (t + 1))`, then `s = 0`: `dehom s ∈ 𝔪ₐ ^ ((t + 1) Δ)` by primality,
--   while `dehom s` has total degree `≤ t Δ < (t + 1) Δ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L238-L252
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L238-L252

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

theorem Nikodym.LowerBound.eq_zero_of_mul_mem_comap_pow {t Δ : ℕ} (hΔ : 0 < Δ) {a : Fin k → K}
    {c s : MvPolynomial (Fin (k + 1)) K} (hc : dehom c ∉ pointIdeal a)
    (hs : s.IsHomogeneous (t * Δ))
    (h : (c * c) ^ Δ * s ∈ ((pointIdeal a ^ (t + 1)).comap dehom) ^ Δ) : s = 0 := by sorry
