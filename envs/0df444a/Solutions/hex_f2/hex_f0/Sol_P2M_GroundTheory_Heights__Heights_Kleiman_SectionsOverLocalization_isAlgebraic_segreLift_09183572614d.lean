-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:57:07.329844+00:00
-- url     : https://prove2.me/submissions/11bdcd8b-5fa2-4751-9ee7-6a7082345c4c

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
import Theorems.hex_80.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) [W.IsPrime] (hrel : IsRelevant W) :
    letI := segreLiftAlgebra W
    Algebra.IsAlgebraic (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) := by
  classical
  let _ := segreLiftAlgebra W
  have : (RingHom.ker (segreLiftMap ι F W)).IsPrime := RingHom.ker_isPrime _
  have hmap : ∀ x, algebraMap (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) (Ideal.Quotient.mk _ x) = segreLiftMap ι F W x :=
    fun x => Ideal.kerLiftAlg_mk (segreLiftMap ι F W) x
  choose c hc using hrel
  have hm : Ideal.Quotient.mk W (∏ k, X ⟨k, c k⟩ : MRing ι F) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.IsPrime.prod_mem_iff]
    simpa using hc
  have hC : ∀ s : MRing ι F, algebraMap (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) (Ideal.Quotient.mk _ (segreIncl ι F s)) =
        Polynomial.C (Ideal.Quotient.mk W s) := fun s => by
    rw [hmap, segreLiftMap_segreIncl]
  have hY : algebraMap (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) (Ideal.Quotient.mk _ (segreY c)) =
        Polynomial.X * Polynomial.C (Ideal.Quotient.mk W (∏ k, X ⟨k, c k⟩)) := by
    rw [hmap]
    simp [segreLiftMap, segreY, segreLiftVal]
  have hX : IsAlgebraic (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial.X : Polynomial (MRing ι F ⧸ W)) := by
    refine ⟨Polynomial.C (Ideal.Quotient.mk _ (segreIncl ι F (∏ k, X ⟨k, c k⟩))) * Polynomial.X -
      Polynomial.C (Ideal.Quotient.mk _ (segreY c)), ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => algebraMap
        (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
        (Polynomial (MRing ι F ⧸ W)) (Polynomial.coeff p 1)) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        if_true, one_ne_zero, if_false, sub_zero, Polynomial.coeff_zero, map_zero, hC,
        Polynomial.C_eq_zero] at h1
      exact hm h1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hC, hY]
      ring
  refine ⟨fun p => ?_⟩
  have : p ∈ Subalgebra.algebraicClosure (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) := by
    rw [p.as_sum_range_C_mul_X_pow]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hX _)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (p.coeff i)
    rw [← hs, ← hC]
    exact isAlgebraic_algebraMap _
  exact this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
