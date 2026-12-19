-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.reductionFidelity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:37:14.846497+00:00
-- url     : https://prove2.me/submissions/0eef9265-0319-404c-b869-59b5813247d2

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

open Matrix
namespace FidelitySum
def lift (A : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0

lemma applyLift (A : L → Matrix I I ℂ) (X : Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply A) X =
    ∑ l, lift (A l) * X * (lift (A l))ᴴ := by
  ext ⟨i,j⟩ ⟨k,m⟩
  simp only [idTensorSuperop,krausApply,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,lift]
  apply Finset.sum_congr rfl
  intro l _
  simp [Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite]

lemma pos (v : EuclideanSpace ℂ (I × I)) (A : Matrix I I ℂ) :
    0 ≤ (pureDensity v * (lift A * pureDensity v * (lift A)ᴴ)).trace.re := by
  let M : Matrix (I × I) Unit ℂ := Matrix.of (fun i _ => v i)
  have e : pureDensity v = M * Mᴴ := by
    ext i j
    simp [M,pureDensity,mul_apply]
  rw [e,Matrix.mul_assoc M Mᴴ,trace_mul_comm M]
  have h := (posSemidef_self_mul_conjTranspose (Mᴴ * lift A * M)).trace_nonneg
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h ⊢
  exact (Complex.nonneg_iff.mp h).1
end FidelitySum

theorem solution [Nonempty I] (A : L → Matrix I I ℂ)
    (hA : KrausTraceBound A) (hm : MinimalKraus A) (s : Finset L) (rho : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) :
    stateEntanglementFidelity (krausApply (fun i : s => A i)) rho ≤
      stateEntanglementFidelity (krausApply A) rho := by
  simp only [stateEntanglementFidelity,FidelitySum.applyLift,Matrix.mul_sum,trace_sum,Complex.re_sum]
  let v := densityPurification rho
  let f := fun i => (pureDensity v * (FidelitySum.lift (A i) * pureDensity v * (FidelitySum.lift (A i))ᴴ)).trace.re
  rw [show (∑ i : s, f i.val) = ∑ i ∈ s, f i from Finset.sum_coe_sort s f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => FidelitySum.pos _ (A i))

end
