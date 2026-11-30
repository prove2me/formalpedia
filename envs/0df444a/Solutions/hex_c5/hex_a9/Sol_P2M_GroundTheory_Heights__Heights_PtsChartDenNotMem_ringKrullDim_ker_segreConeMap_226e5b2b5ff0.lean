-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:44.420031+00:00
-- url     : https://prove2.me/submissions/ff775fe2-3486-40a3-9aee-7c1f3ed786c5

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
import Theorems.hex_44.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segrePoly_update_1dcd3b7e47c8
import Theorems.hex_01.hex_17.Thm_ReciprocityTheory_CA_exists_dim_trdeg_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
set_option maxHeartbeats 1000000
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) [J.IsPrime]
    (i : (k : K) → ι k)
    (h1 : ∀ k, (X (PtsSegreChart.coordEquiv ⟨k, i k⟩) - 1 : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ) ∈ J)
    (d : ℕ) (hd : ringKrullDim (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) = (d : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker (segreConeMap J)) =
      ((d + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : IsDomain (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) := Ideal.Quotient.isDomain J
  let θ : MvPolynomial ((k : K) → ι k) ℂ →ₐ[ℂ]
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) := segreConeMap J
  show ringKrullDim (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) = _
  have : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime _
  have : IsDomain (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) := Ideal.Quotient.isDomain _
  let κ : (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) →ₐ[ℂ]
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) :=
    Ideal.kerLiftAlg θ
  have hκ : Function.Injective κ := Ideal.kerLiftAlg_injective θ
  let _ : Algebra (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    κ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    IsScalarTower.of_algebraMap_eq fun c => (κ.commutes c).symm
  have hκmk : ∀ f, algebraMap (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))
      (Ideal.Quotient.mk _ f) = θ f := fun f => Ideal.kerLiftAlg_mk θ f
  have : Algebra.FiniteType ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  have : Algebra.FiniteType ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ_surjective ℂ J)
  obtain ⟨sA, hAdim, hAtr⟩ :=
    ReciprocityTheory.CA.exists_dim_trdeg_field (K := ℂ) (A := (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))
  obtain ⟨sR, hRdim, hRtr⟩ :=
    ReciprocityTheory.CA.exists_dim_trdeg_field (K := ℂ) (A := (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ))
  have : FaithfulSMul ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr
      (algebraMap ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)).injective
  have : FaithfulSMul (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (MvPolynomial.C_injective Unit _)
  have : FaithfulSMul ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr
      (algebraMap ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)).injective
  have : FaithfulSMul (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hκ
  have hT1 : trdeg ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) +
      trdeg (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)
        (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) =
      trdeg ℂ (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    trdeg_add_eq ℂ (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)
  have hmk1 : ∀ k, Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv ⟨k, i k⟩) :
      MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ) = 1 := by
    intro k
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact h1 k
  have hmkE : ∀ k, Ideal.Quotient.mk J (∏ k' ∈ Finset.univ.erase k,
      (X (PtsSegreChart.coordEquiv ⟨k', i k'⟩) : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) = 1 := by
    intro k
    rw [map_prod]
    exact Finset.prod_eq_one fun k' _ => hmk1 k'
  have hmkI : Ideal.Quotient.mk J (PtsSegreChart.segrePoly i) = 1 := by
    rw [PtsSegreChart.segrePoly, map_prod]
    exact Finset.prod_eq_one fun k _ => hmk1 k
  have hT : θ (X i) = X () := by
    simp only [θ, segreConeMap, aeval_X, hmkI, map_one, mul_one]
  have hTx : ∀ c : Fin (Fintype.card (Σ k, ι k)),
      θ (X (Function.update i (PtsSegreChart.coordEquiv.symm c).1 (PtsSegreChart.coordEquiv.symm c).2)) =
        X () * C (Ideal.Quotient.mk J (X c)) := by
    intro c
    simp only [θ, segreConeMap, aeval_X, segrePoly_update, map_mul, hmkE, mul_one, Sigma.eta,
      Equiv.apply_symm_apply]
  let AC := Subalgebra.algebraicClosure (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
    (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))
  have hRAC : ∀ f, θ f ∈ AC := fun f => by
    rw [Subalgebra.mem_algebraicClosure, ← hκmk]
    exact isAlgebraic_algebraMap _
  have hyAC : ∀ c : Fin (Fintype.card (Σ k, ι k)), C (Ideal.Quotient.mk J (X c)) ∈ AC := fun c => by
    have h2 := hRAC (X i)
    have h3 := hRAC (X (Function.update i (PtsSegreChart.coordEquiv.symm c).1 (PtsSegreChart.coordEquiv.symm c).2))
    rw [hT] at h2
    rw [hTx] at h3
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (IsAlgebraic.of_mul
      (mem_nonZeroDivisors_of_ne_zero (X_ne_zero ()))
      ((Subalgebra.mem_algebraicClosure _ _).mp h2) ((Subalgebra.mem_algebraicClosure _ _).mp h3))
  have hCAC : ∀ f : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ, C (Ideal.Quotient.mk J f) ∈ AC := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h2 := hRAC (C c)
      have h3 : θ (C c) = C (Ideal.Quotient.mk J (C c)) := by
        simp only [θ, segreConeMap, aeval_C, MvPolynomial.algebraMap_apply]
        rfl
      rwa [h3] at h2
    | add f g hf hg =>
      rw [map_add, map_add]
      exact AC.add_mem hf hg
    | mul_X f c hf =>
      rw [map_mul, map_mul]
      exact AC.mul_mem hf (hyAC c)
  have hall : ∀ t : MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J), t ∈ AC := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hCAC f
    | add f g hf hg => exact AC.add_mem hf hg
    | mul_X f u hf =>
      have h2 := hRAC (X i)
      rw [hT] at h2
      exact AC.mul_mem hf h2
  have : Algebra.IsAlgebraic (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    ⟨fun t => (Subalgebra.mem_algebraicClosure _ _).mp (hall t)⟩
  have hT2 : trdeg ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ) +
      trdeg (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
        (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) =
      trdeg ℂ (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) :=
    trdeg_add_eq ℂ (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
  have h0 : trdeg (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker θ)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) = 0 :=
    trdeg_eq_zero
  rw [h0, add_zero] at hT2
  have hK : trdeg (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)
      (MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)) = (1 : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]
  rw [hK, hAtr, ← hT2, hRtr] at hT1
  have hnat : sA + 1 = sR := by exact_mod_cast hT1
  have hsA : sA = d := by
    rw [hAdim] at hd
    exact_mod_cast hd
  rw [hRdim, ← hnat, hsA]
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem
