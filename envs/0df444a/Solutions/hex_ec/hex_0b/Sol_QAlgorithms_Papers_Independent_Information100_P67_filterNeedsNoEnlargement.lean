-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P67.filterNeedsNoEnlargement
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T07:33:56.9129+00:00
-- url     : https://prove2.me/submissions/d6c98fc2-6cd8-442f-b953-e1c82b1a4bd8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2e.hex_e4.Thm_QAlgorithms_Papers_Independent_Information100_P67_recoverableSingleFilter
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67
noncomputable section

open scoped BigOperators ComplexConjugate Matrix ComplexOrder

open MeasureTheory Filter

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P67

variable {A B E R S T X C Y G1 G2 : Type*}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

variable [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

variable [Fintype Y] [DecidableEq Y] [Fintype G1] [DecidableEq G1]

variable [Fintype G2] [DecidableEq G2]

open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace Relabel

lemma channel {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) : IsChannel (fun X : Matrix J J ℂ => X.submatrix e e) := by
  let V : Matrix I J ℂ := Matrix.of fun i j => if j = e i then 1 else 0
  refine ⟨1,fun _ => V,?_,?_⟩
  · simp only [IsKrausFamily,Fin.sum_univ_one]
    ext i j
    rw [Matrix.mul_apply,← e.symm.sum_comp]
    simp [V,Matrix.one_apply]
  · intro X
    simp only [krausApply,Fin.sum_univ_one]
    ext i j
    simp [Matrix.mul_apply,V]

lemma selfDist {I : Type*} [Fintype I] [DecidableEq I] (v : EuclideanSpace ℂ I)
    (hv : IsState v) : sineDistance (pureDensity v) (pureDensity v) = 0 := by
  let P := pureDensity v
  have h : 0 ≤ P := nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star v.ofLp)
  have tr : P.trace.re = 1 := by
    unfold IsState at hv
    have a := EuclideanSpace.norm_sq_eq v
    rw [hv,one_pow] at a
    simp only [P,pureDensity,trace,diag_apply,of_apply,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact a.symm
  have e : CFC.sqrt P * P * CFC.sqrt P = P*P := by
    calc
      _ = CFC.sqrt P * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt P := by rw [CFC.sqrt_mul_sqrt_self P h]
      _ = (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self P h]
  have ss (X : Matrix I I ℂ) (hx : 0 ≤ X) : cfc Real.sqrt X = CFC.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X hx,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  have hp : 0 ≤ P*P := by
    have he : Pᴴ = P := (nonneg_iff_posSemidef.mp h).isHermitian.eq
    simpa only [he] using (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self P))
  have hf : rootFidelity P P = 1 := by
    rw [rootFidelity,ss P h,e,
      ss (P*P) hp,CFC.sqrt_mul_self P h,tr]
  simp [sineDistance,squaredFidelity,show rootFidelity (pureDensity v) (pureDensity v) = 1 from hf]

lemma exactRecovery (psi : EuclideanSpace ℂ ((A × B) × R)) (hpsi : IsState psi)
    (delta : ℝ) (hd0 : 0 < delta)
    (h : Real.logb 2 (Fintype.card A) ≤ max
      (smoothConditionalMaxEntropy (traceRight (pureDensity psi)) (delta ^ 2 / 16) +
      4 * Real.logb 2 (1 / delta) + 4) 0 + 1) :
    ∃ Z : Matrix (Fin (Fintype.card A)) A ℂ,
      ∃ rec : Superop (Fin (Fintype.card A) × B) (A × B),
        FilterGuarantee psi delta (Fintype.card A) Z rec := by
  let e := Fintype.equivFin A
  let f := Equiv.prodCongr e (Equiv.refl B)
  let g := Equiv.prodCongr f (Equiv.refl R)
  let Z : Matrix (Fin (Fintype.card A)) A ℂ := fun i a => if a = e.symm i then 1 else 0
  let recov : Superop (Fin (Fintype.card A) × B) (A × B) := fun X => X.submatrix f f
  let v := filteredKet Z psi
  have val (i : (A × B) × R) : v (g i) = psi i := by
    simp [v,filteredKet,Z,g,f]
  have n : ‖v‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,← g.sum_comp]
    simp_rw [val]
    rw [← EuclideanSpace.norm_sq_eq,show ‖psi‖ = 1 from hpsi,one_pow]
  have nv : IsState v := by unfold IsState; nlinarith [norm_nonneg v]
  have eq : mapFirst recov (pureDensity v) = pureDensity psi := by
    ext i j
    change v (g i) * conj (v (g j)) = _
    rw [val,val]; rfl
  refine ⟨Z,recov,?_⟩
  unfold FilterGuarantee
  dsimp only
  have nu : ‖filteredKet Z psi‖ ^ 2 = 1 := n
  rw [nu,Real.sqrt_one,inv_one,one_smul]
  exact ⟨zero_lt_one,nv,channel f,by rw [eq,selfDist psi hpsi]; exact hd0.le,h⟩
end Relabel

theorem solution [Nonempty A] [Nonempty B] [Nonempty R]
    (psi : EuclideanSpace ℂ ((A × B) × R)) (hpsi : IsState psi)
    (delta : ℝ) (hd0 : 0 < delta) (hd1 : delta < 1 / 2) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Fintype.card A ∧ ∃ Z : Matrix (Fin L) A ℂ,
      ∃ rec : Superop (Fin L × B) (A × B), FilterGuarantee psi delta L Z rec := by
  obtain ⟨L,hL,Z,recov,h⟩ := recoverableSingleFilter psi hpsi delta hd0 hd1
  by_cases e : L ≤ Fintype.card A
  · exact ⟨L,hL,e,Z,recov,h⟩
  refine ⟨Fintype.card A,Fintype.card_pos,le_rfl,Relabel.exactRecovery psi hpsi delta hd0 ?_⟩
  exact (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast (Fintype.card_pos (α := A))) (by exact_mod_cast le_of_not_ge e)).trans
      h.2.2.2.2

end
