-- Prove2me | solution 1 for HKOT23.BHH.groundSpaceDifference_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:08.928801+00:00
-- url     : https://prove2.me/submissions/16f88271-2a69-405d-af52-03059067c3ed

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Mathlib
import Theorems.hex_c1.hex_0f.Thm_HKOT23_BHH_groundSpaceDifference_mul_zero
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem groundSpaceDifference_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : ℕ → E →L[ℂ] E) (N : ℕ) :
    (∑ i : Fin N,groundSpaceDifference G i)=G 0-G N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin N,groundSpaceDifference G i)+(G N-G (N+1))=G 0-G (N+1)
    rw [ih]
    abel





end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem inner_orthogonal_sum {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (s : Finset I) (i : I) (hi : i ∈ s) :
    inner ℂ (∑ j ∈ s,z j) (z i)=inner ℂ (z i) (z i) := by
  rw [sum_inner]
  exact Finset.sum_eq_single i (fun j _ hji => horth j i hji)
    (fun h => (h hi).elim)

theorem orthogonal_sum_norm_sq {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (s : Finset I) :
    ‖∑ j ∈ s,z j‖^2=∑ j ∈ s,‖z j‖^2 := by
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (∑ j ∈ s,z j)
  change ‖∑ j ∈ s,z j‖^2=(inner ℂ (∑ j ∈ s,z j) (∑ j ∈ s,z j)).re at hn
  rw [hn,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_orthogonal_sum z horth s j hj]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (z j)).symm





end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (G : ℕ → E →L[ℂ] E)
    (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N : ℕ) (x : E) (hx : G N x=0) :
    x=(∑ i : Fin N,HKOT23.BHH.groundSpaceDifference G i x) ∧
      (∀ i j : Fin N,i ≠ j → inner ℂ (HKOT23.BHH.groundSpaceDifference G i x)
        (HKOT23.BHH.groundSpaceDifference G j x)=0) ∧
      ‖x‖^2=(∑ i : Fin N,‖HKOT23.BHH.groundSpaceDifference G i x‖^2) := by
  classical
  have hsum : x=∑ i : Fin N,HKOT23.BHH.groundSpaceDifference G i x := by
    have he := congrArg (fun S : E →L[ℂ] E => S x) (HKOT23.BHH.groundSpaceDifference_sum G N)
    simpa [hzero,hx] using he.symm
  have horth (i j : Fin N) (hij : i ≠ j) :
      inner ℂ (HKOT23.BHH.groundSpaceDifference G i x) (HKOT23.BHH.groundSpaceDifference G j x)=0 := by
    have hs : IsSelfAdjoint (HKOT23.BHH.groundSpaceDifference G i) := (hG i).sub (hG (i+1))
    have hm := HKOT23.BHH.groundSpaceDifference_mul_zero G hnest i j
      (fun h => hij (Fin.ext h))
    calc
      _ = inner ℂ x (HKOT23.BHH.groundSpaceDifference G i (HKOT23.BHH.groundSpaceDifference G j x)) :=
        hs.isSymmetric x _
      _ = inner ℂ x ((HKOT23.BHH.groundSpaceDifference G i*HKOT23.BHH.groundSpaceDifference G j) x) := rfl
      _ = 0 := by rw [hm]; simp
  refine ⟨hsum,horth,?_⟩
  conv_lhs => rw [hsum]
  exact HKOT23.BHH.orthogonal_sum_norm_sq (fun i : Fin N => HKOT23.BHH.groundSpaceDifference G i x)
    horth Finset.univ
