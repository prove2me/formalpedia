-- Prove2me | solution 1 for P06_CharTwoDeterminantMatching
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:14:37.558848+00:00
-- url     : https://prove2.me/submissions/d778f942-622a-4f03-82ff-1d86c1ab3a56

import Definitions.hex_9f.hex_0a.Def_P06_CharTwoMatchingModel

open P06CharTwoMatching

theorem solution {α R : Type} [Fintype α] [DecidableEq α]
    [Fintype (InvolutivePerm α)] [Fintype (FiniteMatching α)] [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (M : Matrix α α R)
    (hsym : ∀ i j, M i j = M j i) :
    M.det = ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) := by
  classical
  letI : Fintype (Equiv.Perm α) := Equiv.instFintype
  rw [Matrix.det_apply]
  calc
    (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i, M (σ i) i) =
        ∑ σ : Equiv.Perm α, ∏ i, M i (σ i) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          calc
            Equiv.Perm.sign σ • ∏ i, M (σ i) i = ∏ i, M (σ i) i :=
              char_two_perm_sign_smul hchar σ _
            _ = ∏ i, M i (σ i) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hsym (σ i) i
    _ = ∑ m : FiniteMatching α, ∏ i, M i (matchingPerm m i) :=
      symmetric_permutation_sum_eq_matching_sum hchar M hsym



#print axioms solution
