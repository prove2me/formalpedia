-- Prove2me | solution 1 for RandomDimReduction.Channel.Supplement.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:35:02.37585+00:00
-- url     : https://prove2.me/submissions/95de2bf6-9008-4e96-8ebb-236ef9cbe190

import Definitions.hex_9f.hex_5b.Def_RandomDimReduction_Channel_Supplement_SubalgebraCP

set_option autoImplicit false
noncomputable section

open RandomDimReduction.Channel.Supplement

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (S : NonUnitalSubalgebra ℂ (H →L[ℂ] H))
    (hA : A.IsPositive) (hcomm : ∀ X : S, (X : H →L[ℂ] H) * A = A * (X : H →L[ℂ] H)) :
    CompletelyPositiveOn S (leftMultiplication S A) := by
  have hA0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr hA
  obtain ⟨B, hBB, hBpos, hBcomm⟩ : ∃ B : H →L[ℂ] H, B * B = A ∧ B.IsPositive ∧
      ∀ Y : S, Commute B (Y : H →L[ℂ] H) := by
    refine ⟨CFC.sqrt A, CFC.sqrt_mul_sqrt_self A hA0,
      (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg A), fun Y => ?_⟩
    have hAY : Commute A (Y : H →L[ℂ] H) := (hcomm Y).symm
    exact hAY.cfcₙ_nnreal NNReal.sqrt
  have hAsa : ContinuousLinearMap.adjoint A = A :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hA.isSelfAdjoint
  intro r X hX
  have hadj : ∀ i j, ContinuousLinearMap.adjoint (X i j : H →L[ℂ] H) = (X j i : H →L[ℂ] H) :=
    hX.1
  have hpos : ∀ v : Fin r → H,
      0 ≤ (∑ i, ∑ j, inner ℂ (v i) ((X i j : H →L[ℂ] H) (v j))).re := hX.2
  refine ⟨?_, ?_⟩
  · intro i j
    show ContinuousLinearMap.adjoint (A * (X i j : H →L[ℂ] H)) = A * (X j i : H →L[ℂ] H)
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, hadj i j, hAsa]
    exact hcomm (X j i)
  · intro v
    have key : ∀ i j, inner ℂ (v i) ((A * (X i j : H →L[ℂ] H)) (v j)) =
        inner ℂ (B (v i)) ((X i j : H →L[ℂ] H) (B (v j))) := by
      intro i j
      have h1 : A * (X i j : H →L[ℂ] H) = B * ((X i j : H →L[ℂ] H) * B) := by
        rw [← hBB, mul_assoc, (hBcomm (X i j)).eq]
      rw [h1, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      exact (hBpos.inner_left_eq_inner_right _ _).symm
    have hgoal : (∑ i, ∑ j, inner ℂ (v i) ((A * (X i j : H →L[ℂ] H)) (v j))) =
        ∑ i, ∑ j, inner ℂ (B (v i)) ((X i j : H →L[ℂ] H) (B (v j))) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      exact key i j
    show 0 ≤ (∑ i, ∑ j, inner ℂ (v i) ((A * (X i j : H →L[ℂ] H)) (v j))).re
    rw [hgoal]
    exact hpos (fun i => B (v i))
