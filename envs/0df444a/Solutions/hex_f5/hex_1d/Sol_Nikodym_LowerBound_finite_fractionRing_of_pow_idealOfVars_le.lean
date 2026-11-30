-- Prove2me | solution 1 for Nikodym.LowerBound.finite_fractionRing_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:09.328366+00:00
-- url     : https://prove2.me/submissions/05782890-680f-43ad-94f0-3ca094fdfbe9

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))] :
    Module.Finite (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)) := by
  haveI hfin : Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    finite_of_pow_idealOfVars_le' hJh hy hN halg
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    Algebra.IsIntegral.of_finite _ _
  obtain ⟨b, hb⟩ := hfin.fg_top
  have inj : Function.Injective
      (algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin n) K ⧸ J))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))).injective.comp (IsFractionRing.injective _ _)
  have key := IsFractionRing.ideal_span_singleton_map_subset (MvPolynomial (Fin s) K)
    (K := FractionRing (MvPolynomial (Fin s) K)) (L := FractionRing (MvPolynomial (Fin n) K ⧸ J))
    (a := (1 : MvPolynomial (Fin n) K ⧸ J)) (b := (b : Set (MvPolynomial (Fin n) K ⧸ J))) inj
    (by rw [hb]; exact fun x _ ↦ Submodule.mem_top)
  classical
  refine ⟨⟨b.image (algebraMap _ _), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro x _
  apply key
  rw [map_one, Ideal.span_singleton_one]
  exact Submodule.mem_top
end Nikodym.LowerBound
