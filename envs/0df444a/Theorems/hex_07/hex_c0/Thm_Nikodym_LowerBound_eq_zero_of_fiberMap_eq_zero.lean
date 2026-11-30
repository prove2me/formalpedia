-- Prove2me | Theorems.hex_07.hex_c0.Thm_Nikodym_LowerBound_eq_zero_of_fiberMap_eq_zero
-- name    : Nikodym.LowerBound.eq_zero_of_fiberMap_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:17:11.136142+00:00
-- url     : https://prove2.me/theorems/07c0dc15-c1be-4731-ac74-2dca143dd02b
-- title:
--   Lower Bound: eq zero of fiber Map eq zero
-- statement:
--   Node A08 (steps 3–6): **the fiber map is injective on `R_t`.** If `F` is homogeneous of degree
--   `t` and `Φ F = 0`, then the matrix `A` of multiplication by `(c * c) • F` on `M = span S (range r)`
--   has entries in `𝔮 := dehom⁻¹ (𝔪ₐ ^ (t + 1))`, so `A.det ∈ 𝔮 ^ Δ`; but
--   `A.det = (c * c) ^ Δ * N(F)` with `N(F) ∈ S` a form of degree `t Δ` (A07′), which forces
--   `N(F) = 0` (`eq_zero_of_mul_mem_comap_pow`), hence `A.det = 0`, hence `(c * c) • F = 0` and
--   `F = 0`. The `Frac S`-algebra structure on `Frac R` is `FractionRing.liftAlgebra`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L484-L547
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L484-L547

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin (k + 1) → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] fracModule
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem Nikodym.LowerBound.eq_zero_of_fiberMap_eq_zero [Infinite K]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hli : LinearIndependent (MvPolynomial (Fin (k + 1)) K) r)
    (b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin (k + 1)) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)))
    (hb : ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i))
    {c : MvPolynomial (Fin (k + 1)) K} (hc0 : c ≠ 0)
    (hc : ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin (k + 1)) K) (Set.range r))
    {a : Fin k → K} (ha : dehom c ∉ pointIdeal a) {t : ℕ} {F : MvPolynomial (Fin n) K ⧸ J}
    (hF : IsHomogeneousElem J F t) (hΦ : fiberMap halg hli hc a t F = 0) : F = 0 := by sorry
