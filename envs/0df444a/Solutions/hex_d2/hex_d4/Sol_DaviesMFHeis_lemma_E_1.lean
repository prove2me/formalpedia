-- Prove2me | solution 1 for DaviesMFHeis.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:52:03.961136+00:00
-- url     : https://prove2.me/submissions/a6bb4d39-8464-4fd5-bb0a-0f5f66b033d2

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Mathlib

/- Solution for DaviesMFHeis.lemma_E_1 (Basso et al., arXiv:2607.21798v1, Lemma E.1). -/

open Matrix

namespace DaviesMFHeis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dE1_bohr_lin {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {J : Type} [Fintype J]
    (c : J → ℂ) (B : J → Matrix ι ι ℂ) (ω : ℝ) :
    MFHeisGibbs.bohrComp hH (∑ b, c b • B b : Matrix ι ι ℂ) ω = ∑ b, c b • MFHeisGibbs.bohrComp hH (B b) ω := by
  simp only [MFHeisGibbs.bohrComp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  split_ifs <;> simp

lemma dE1_diss_expand {J : Type} [Fintype J] (u : J → ℂ) (C : J → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) :
    dissipator (∑ b, u b • C b) X = ∑ c, ∑ b, (star (u b) * u c) •
      ((C b)ᴴ * X * C c - (1 / 2 : ℂ) • ((C b)ᴴ * C c * X + X * ((C b)ᴴ * C c))) := by
  simp only [dissipator, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply, conjTranspose_sum,
    conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Finset.smul_sum, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_assoc, mul_comm]
  · congr 1 <;> refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_ <;>
      congr 1 <;> ring


lemma dE1_diss_apply (C X : Matrix ι ι ℂ) :
    dissipator C X = Cᴴ * X * C - (1 / 2 : ℂ) • (Cᴴ * C * X + X * (Cᴴ * C)) := by
  simp [dissipator, Matrix.mul_assoc]

theorem dE1 {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) {J : Type} [Fintype J] [DecidableEq J] (A B : J → Matrix ι ι ℂ)
    (U : Matrix J J ℂ) (hU : U ∈ Matrix.unitaryGroup J ℂ) (hAB : ∀ a, A a = ∑ b, U a b • B b) :
    daviesGen hH γ A = daviesGen hH γ B := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hcoef : ∀ b c, ∑ a, star (U a b) * U a c = if b = c then 1 else 0 := by
    intro b c; have := congrFun (congrFun hU' b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine LinearMap.ext fun X => ?_
  simp only [daviesGen, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine congrArg _ ?_
  have hA : ∀ a, dissipator (MFHeisGibbs.bohrComp hH (A a) ω) X = ∑ c, ∑ b, (star (U a b) * U a c) •
      ((MFHeisGibbs.bohrComp hH (B b) ω)ᴴ * X * MFHeisGibbs.bohrComp hH (B c) ω - (1 / 2 : ℂ) •
        ((MFHeisGibbs.bohrComp hH (B b) ω)ᴴ * MFHeisGibbs.bohrComp hH (B c) ω * X +
          X * ((MFHeisGibbs.bohrComp hH (B b) ω)ᴴ * MFHeisGibbs.bohrComp hH (B c) ω))) := fun a => by
    rw [hAB a, dE1_bohr_lin, dE1_diss_expand]
  simp only [hA, dE1_diss_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hcoef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end DaviesMFHeis

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) {J : Type} [Fintype J] [DecidableEq J] (A B : J → Matrix ι ι ℂ)
    (U : Matrix J J ℂ) (hU : U ∈ Matrix.unitaryGroup J ℂ) (hAB : ∀ a, A a = ∑ b, U a b • B b) :
    DaviesMFHeis.daviesGen hH γ A = DaviesMFHeis.daviesGen hH γ B :=
  DaviesMFHeis.dE1 hH γ A B U hU hAB
