-- Prove2me | solution 1 for HKOT23.BHH.martingale_localization_of_commutation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:53.03821+00:00
-- url     : https://prove2.me/submissions/72357dea-6934-48b6-9432-21ffde8da6d8

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I E : Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : I → E →L[ℂ] E) (hA : ∀ i,IsSelfAdjoint (A i))
    (horth : ∀ i j,i ≠ j → A i*A j=0)
    (x : E) (hx : x=∑ j,A j x) (Q : I → E →L[ℂ] E)
    (window : I → Finset I) (hself : ∀ i,i ∈ window i)
    (hcomm : ∀ i j,j ∉ window i → A j*Q i=Q i*A j) (i : I) :
    inner ℂ x (Q i (A i x))=
      inner ℂ (∑ j ∈ window i,A j x) (Q i (A i x)) := by
  have hout (j : I) (hj : j ∉ window i) : inner ℂ (A j x) (Q i (A i x))=0 := by
    have hji : j ≠ i := by intro he; subst j; exact hj (hself i)
    have hvec : A j (Q i (A i x))=0 := by
      calc
        _ = ((A j*Q i)*A i) x := rfl
        _ = ((Q i*A j)*A i) x :=
          congrArg (fun S : E →L[ℂ] E => (S*A i) x) (hcomm i j hj)
        _ = Q i ((A j*A i) x) := rfl
        _ = 0 := by rw [horth j i hji]; simp
    calc
      _ = inner ℂ x (A j (Q i (A i x))) := (hA j).isSymmetric x _
      _ = 0 := by rw [hvec]; simp
  calc
    _ = ∑ j,inner ℂ (A j x) (Q i (A i x)) := by
      conv_lhs => lhs; rw [hx]
      exact sum_inner _ _ _
    _ = ∑ j ∈ window i,inner ℂ (A j x) (Q i (A i x)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact hout j hj
    _ = _ := (sum_inner _ _ _).symm
