-- Prove2me | Theorems.hex_07.hex_fa.Thm_Nikodym_LowerBound_homHilbert_le_rank_mul_choose
-- name    : Nikodym.LowerBound.homHilbert_le_rank_mul_choose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:17:58.974254+00:00
-- url     : https://prove2.me/theorems/07fac9be-c65b-545e-a121-bd9d1ec19c8b
-- title:
--   Lower Bound: hom Hilbert le rank mul choose
-- statement:
--   Node A08: **the uniform upper bound in the shared setting.** With `Δ` the generic rank, `c` a
--   conductor and `a` a point with `dehom c ∉ 𝔪ₐ`, the fiber map `Φ : R_t → (Fin Δ → T ⧸ 𝔪ₐ ^ (t + 1))`
--   is injective, so `homHilbert J t ≤ Δ * (t + k).choose k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L555-L588
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L555-L588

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

theorem Nikodym.LowerBound.homHilbert_le_rank_mul_choose [Infinite K]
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
    {a : Fin k → K} (ha : dehom c ∉ pointIdeal a) (t : ℕ) :
    homHilbert J t ≤ Δ * (t + k).choose k := by sorry
