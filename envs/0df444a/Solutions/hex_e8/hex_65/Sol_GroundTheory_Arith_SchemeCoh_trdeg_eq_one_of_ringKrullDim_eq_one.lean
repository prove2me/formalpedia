-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.trdeg_eq_one_of_ringKrullDim_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:50.437846+00:00
-- url     : https://prove2.me/submissions/62759d21-1de5-4f12-a120-9b6ba8ed0303

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
import Theorems.hex_a9.hex_f5.Thm_GroundTheory_Arith_SchemeCoh_ringKrullDim_le_of_isIntegral
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (k R K : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
  [IsScalarTower k R K]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hR : ringKrullDim R = 1) : Algebra.trdeg k K = 1 := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) R :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.Finite (MvPolynomial (Fin s) k) R := hfin
  have hdim : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have hle := ringKrullDim_le_of_isIntegral (A := MvPolynomial (Fin s) k) (R := R) hg
  rw [hdim, hR] at hle
  have hs1 : s ≤ 1 := by exact_mod_cast hle
  have : FaithfulSMul (MvPolynomial (Fin s) k) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective R K)
  have h1 : Algebra.trdeg k R = s := by
    rw [← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := R), MvPolynomial.trdeg_of_isDomain,
      trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := R)]
    simp
  have h2 : Algebra.trdeg k K = s := by
    have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
    rw [← trdeg_add_eq k R (A := K), h1, trdeg_eq_zero (R := R) (A := K), add_zero]
  rcases Nat.lt_or_ge s 1 with h0 | h1'
  · exfalso
    have hs0 : s = 0 := by omega
    subst hs0
    have : Algebra.IsIntegral k (MvPolynomial (Fin 0) k) :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId k (MvPolynomial (Fin 0) k))
        (MvPolynomial.C_surjective (Fin 0))
    have : Algebra.IsIntegral k R := Algebra.IsIntegral.trans (MvPolynomial (Fin 0) k)
    have hfield : IsField R :=
      (Algebra.IsIntegral.isField_iff_isField (algebraMap k R).injective).1 (Field.toIsField k)
    rw [ringKrullDim_eq_zero_of_isField hfield] at hR
    exact zero_ne_one hR
  · rw [h2, le_antisymm hs1 h1']
    simp
end GroundTheory.Arith.SchemeCoh
