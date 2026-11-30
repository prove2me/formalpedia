-- Prove2me | solution 1 for Nikodym.LowerBound.norm_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:41:58.825662+00:00
-- url     : https://prove2.me/submissions/eb4cc9e8-06bd-4da1-b210-00a9b1861d3f

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Theorems.hex_60.hex_8e.Thm_Nikodym_LowerBound_isHomogeneous_of_forall_scaleEquiv_eq
import Theorems.hex_a4.hex_e9.Thm_Nikodym_LowerBound_scaleQuotEquiv_mk
import Theorems.hex_28.hex_9a.Thm_Nikodym_LowerBound_algebraMap_C_eq_mk
import Theorems.hex_9f.hex_34.Thm_Nikodym_LowerBound_scaleQuotEquiv_algebraMap
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    [J.IsPrime] [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    {F : MvPolynomial (Fin n) K ⧸ J} {t : ℕ} (hF : IsHomogeneousElem J F t)
    {c : MvPolynomial (Fin s) K}
    (hc : algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K)) c =
      Algebra.norm (FractionRing (MvPolynomial (Fin s) K))
        (algebraMap (MvPolynomial (Fin n) K ⧸ J) (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F)) :
    c.IsHomogeneous (t * Module.finrank (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))) := by
  obtain ⟨G, hG, rfl⟩ := hF
  apply isHomogeneous_of_forall_scaleEquiv_eq
  intro u
  apply IsFractionRing.injective (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
  -- the scaling automorphisms of the fraction fields
  let τ : FractionRing (MvPolynomial (Fin s) K) ≃+* FractionRing (MvPolynomial (Fin s) K) :=
    IsFractionRing.ringEquivOfRingEquiv (scaleEquiv (σ := Fin s) u).toRingEquiv
  let σ : FractionRing (MvPolynomial (Fin n) K ⧸ J) ≃+* FractionRing (MvPolynomial (Fin n) K ⧸ J) :=
    IsFractionRing.ringEquivOfRingEquiv (scaleQuotEquiv hJh u).toRingEquiv
  have hτ : ∀ a : MvPolynomial (Fin s) K, τ (algebraMap _ _ a) = algebraMap _ _ (scaleEquiv u a) :=
    fun a ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a
  have hσ : ∀ r : MvPolynomial (Fin n) K ⧸ J,
      σ (algebraMap _ _ r) = algebraMap _ _ (scaleQuotEquiv hJh u r) :=
    fun r ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r
  -- compatibility with `algebraMap (Frac S) (Frac R)`
  have he : (algebraMap (FractionRing (MvPolynomial (Fin s) K))
        (FractionRing (MvPolynomial (Fin n) K ⧸ J))).comp (τ : _ →+* _) =
      (σ : _ →+* _).comp (algebraMap (FractionRing (MvPolynomial (Fin s) K))
        (FractionRing (MvPolynomial (Fin n) K ⧸ J))) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin s) K))
    refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [hτ, ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K)
        (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K)
        (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)
        (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)
        (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      hσ, scaleQuotEquiv_algebraMap hJh hy halg]
  -- `σ_u F = u ^ t • F`
  have hx : σ (algebraMap _ _ (Ideal.Quotient.mk J G)) =
      algebraMap (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))
        (algebraMap _ _ (C ((u : K) ^ t) : MvPolynomial (Fin s) K)) *
        algebraMap _ _ (Ideal.Quotient.mk J G) := by
    rw [hσ, scaleQuotEquiv_mk, scaleEquiv_apply_isHomogeneous u hG, map_mul, map_mul,
      ← algebraMap_C_eq_mk halg,
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J),
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) K)
        (FractionRing (MvPolynomial (Fin s) K))]
  have hnorm := Algebra.norm_eq_of_equiv_equiv τ σ he (algebraMap _ _ (Ideal.Quotient.mk J G))
  rw [eq_comm, RingEquiv.symm_apply_eq, hx, map_mul, Algebra.norm_algebraMap, ← hc, hτ, ← map_pow,
    ← map_mul] at hnorm
  rw [← hnorm, ← C_pow, ← pow_mul]
end Nikodym.LowerBound
