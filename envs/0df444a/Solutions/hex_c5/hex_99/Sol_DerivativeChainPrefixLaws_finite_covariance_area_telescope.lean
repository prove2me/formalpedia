-- Prove2me | solution 1 for DerivativeChainPrefixLaws.finite_covariance_area_telescope
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:55:28.47712+00:00
-- url     : https://prove2.me/submissions/edf13091-4629-4572-99b6-c5437d7f2cbb

import Mathlib
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Theorems.hex_f7.hex_e4.Thm_DerivativeChainPrefixLaws_scalar_area_superadd
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section





theorem matrixArea_add (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matrixArea A+matrixArea B ≤ matrixArea (A+B) := by
  have hA10 : A 1 0=A 0 1 := by simpa using hA.isHermitian.apply 0 1
  have hB10 : B 1 0=B 0 1 := by simpa using hB.isHermitian.apply 0 1
  have hAd : 0 ≤ A 0 0*A 1 1-(A 0 1)^2 := by
    simpa only [Matrix.det_fin_two,hA10,pow_two] using hA.det_nonneg
  have hBd : 0 ≤ B 0 0*B 1 1-(B 0 1)^2 := by
    simpa only [Matrix.det_fin_two,hB10,pow_two] using hB.det_nonneg
  have H := scalar_area_superadd (A 0 0) (A 0 1) (A 1 1) (B 0 0) (B 0 1) (B 1 1)
    hA.diag_nonneg hA.diag_nonneg hB.diag_nonneg hB.diag_nonneg hAd hBd
  simpa only [matrixArea,Matrix.det_fin_two,Matrix.add_apply,hA10,hB10,pow_two] using H

theorem matrixArea_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ) (hw : 0 ≤ w) :
    matrixArea (w • A)=w*matrixArea A := by
  simp only [matrixArea,Matrix.det_smul,Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq hw]

theorem sum_matrixArea_le {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i,(A i).PosSemidef) :
    (∑ i,matrixArea (A i)) ≤ matrixArea (∑ i,A i) := by
  classical
  have H (s : Finset ι) : (∑ i ∈ s,matrixArea (A i)) ≤ matrixArea (∑ i ∈ s,A i) := by
    induction s using Finset.induction_on with
    | empty => simp [matrixArea]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (add_le_add (le_refl (matrixArea (A i))) ih).trans
        (matrixArea_add (A i) (∑ j ∈ s,A j) (hA i)
          (Matrix.posSemidef_sum s (fun j _ => hA j)))
  simpa using H Finset.univ

theorem weighted_matrixArea_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i)
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i,(A i).PosSemidef) :
    (∑ i,w i*matrixArea (A i)) ≤ matrixArea (∑ i,w i • A i) := by
  calc
    _ = ∑ i,matrixArea (w i • A i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [matrixArea_smul (A i) (w i) (hw i)]
    _ ≤ _ := sum_matrixArea_le (fun i => w i • A i) (fun i => (hA i).smul (hw i))

end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws


theorem solution
    (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (G : (k : ℕ) → Fin (k+1) → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (hG : ∀ k<n,∀ i,(G k i).PosSemidef) (hS0 : S 0=0)
    (hstep : ∀ k<n,S (k+1)-S k=∑ i,(k+1:ℝ)⁻¹ • G k i) :
    (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*_root_.DerivativeChainPrefixLaws.matrixArea (G k i)) ≤ _root_.DerivativeChainPrefixLaws.matrixArea (S n) := by
  have hD (k : ℕ) (hk : k<n) : (S (k+1)-S k).PosSemidef := by
    rw [hstep k hk]
    exact Matrix.posSemidef_sum Finset.univ (fun i _ => (hG k hk i).smul (by positivity))
  calc
    _ ≤ ∑ k ∈ Finset.range n,_root_.DerivativeChainPrefixLaws.matrixArea (S (k+1)-S k) := by
      apply Finset.sum_le_sum
      intro k hk
      have H := _root_.DerivativeChainPrefixLaws.weighted_matrixArea_le (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹)
        (fun _ => by positivity) (G k) (hG k (Finset.mem_range.mp hk))
      rwa [← hstep k (Finset.mem_range.mp hk)] at H
    _ ≤ _root_.DerivativeChainPrefixLaws.matrixArea (∑ k ∈ Finset.range n,(S (k+1)-S k)) := by
      have H := _root_.DerivativeChainPrefixLaws.sum_matrixArea_le (fun i : Fin n => S (i.val+1)-S i.val)
        (fun i => hD i.val i.isLt)
      rw [← Fin.sum_univ_eq_sum_range (fun k => _root_.DerivativeChainPrefixLaws.matrixArea (S (k+1)-S k)) n,
        ← Fin.sum_univ_eq_sum_range (fun k => S (k+1)-S k) n]
      exact H
    _ = _ := by rw [Finset.sum_range_sub,hS0,sub_zero]
