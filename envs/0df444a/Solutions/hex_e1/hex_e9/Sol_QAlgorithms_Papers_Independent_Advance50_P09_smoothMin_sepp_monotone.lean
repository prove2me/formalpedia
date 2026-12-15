-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P09.smoothMin_sepp_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:57:44.881731+00:00
-- url     : https://prove2.me/submissions/0aa31aef-b2f0-4b19-8899-e1e47392fc63

import Definitions.hex_7b.hex_74.Def_QAlgorithms_Papers_Independent_Advance50_P09

noncomputable section

open Filter Set

open scoped Topology Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P09

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

lemma p09_psd_sum {ι : Type*} [Fintype ι] {k : ℕ} (f : Fin k → Matrix ι ι ℂ)
    (hf : ∀ j, (f j).PosSemidef) : (∑ j, f j).PosSemidef := by
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih

lemma p09_dual_effect {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {k : ℕ} (E : Fin k → Matrix κ ι ℂ) (hE : IsKrausFamily E) (A : Matrix κ κ ℂ)
    (hA : IsEffect A) : IsEffect (∑ j, (E j)ᴴ * A * E j) := by
  refine ⟨p09_psd_sum _ fun j => hA.1.conjTranspose_mul_mul_same (E j), ?_⟩
  have h1 : (1 : Matrix ι ι ℂ) - ∑ j, (E j)ᴴ * A * E j = ∑ j, (E j)ᴴ * (1 - A) * E j := by
    unfold IsKrausFamily at hE
    rw [← hE, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h1]
  exact p09_psd_sum _ fun j => hA.2.conjTranspose_mul_mul_same (E j)

lemma p09_dual_prob {ι κ : Type*} [Fintype ι] [Fintype κ]
    {k : ℕ} (E : Fin k → Matrix κ ι ℂ) (A : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    effectProb (∑ j, (E j)ᴴ * A * E j) X = effectProb A (krausApply E X) := by
  unfold effectProb krausApply
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem solution {m : ℕ} (H J : MultipartiteSystem m) (rho : MultipartiteOperator H)
    (hrho : IsDensityMatrix rho) (eps : ℝ) (heps : 0 ≤ eps)
    (Phi : Superop (ProductBasis H) (ProductBasis J)) (hPhi : IsSEPP Phi) :
    operatorSmoothMinEntanglement (Phi rho) eps ≤ operatorSmoothMinEntanglement rho eps := by
  obtain ⟨⟨k, E, hE, hPhiE⟩, hsep⟩ := hPhi
  unfold operatorSmoothMinEntanglement
  refine sSup_le ?_
  rintro e ⟨A, hA, hprob, rfl⟩
  set B := ∑ j, (E j)ᴴ * A * E j with hB
  have hBeff : IsEffect B := p09_dual_effect E hE A hA
  have hBprob : ∀ X, effectProb B X = effectProb A (Phi X) := fun X => by
    rw [hPhiE]; exact p09_dual_prob E A X
  refine le_trans ?_ (le_sSup ⟨B, hBeff, by rw [hBprob]; exact hprob, rfl⟩)
  refine le_sInf ?_
  rintro v ⟨sigma, hsig, rfl⟩
  refine sInf_le ⟨Phi sigma, hsep sigma hsig, ?_⟩
  rw [hBprob]
