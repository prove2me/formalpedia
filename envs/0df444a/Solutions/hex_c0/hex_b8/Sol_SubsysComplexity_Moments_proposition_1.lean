-- Prove2me | solution 1 for SubsysComplexity.Moments.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:30.83336+00:00
-- url     : https://prove2.me/submissions/3598b073-7d73-42c4-b630-fbde3b505cae

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Definitions.hex_24.hex_77.Def_SubsysComplexity_Moments_Designs
import Theorems.hex_ee.hex_5b.Thm_SubsysComplexity_Moments_eq_C39
import Theorems.hex_a4.hex_f0.Thm_SubsysComplexity_Moments_eq_C41_C45

noncomputable section

open SubsysComplexity.Moments
open Matrix MeasureTheory
open scoped Matrix ComplexOrder

namespace A8P1

open QAdvFew.PoQOracle.Supplement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tensorPow_mul (k : ℕ) (X Y : Matrix ι ι ℂ) :
    tensorPow k (X * Y) = tensorPow k X * tensorPow k Y := by
  ext i j
  simp only [tensorPow, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma tensorPow_one (k : ℕ) : tensorPow k (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  simp only [tensorPow, one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])

/-- The `k`-fold channel of a probability measure is unital. -/
lemma kfold_one (k : ℕ) (μ : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] :
    kfoldChannel k μ 1 = 1 := by
  ext x y
  have h : ∀ U : Matrix.unitaryGroup ι ℂ,
      (tensorPow k (U : Matrix ι ι ℂ) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) *
        tensorPow k ((U : Matrix ι ι ℂ)ᴴ)) x y =
        (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) x y := by
    intro U
    rw [Matrix.mul_one, ← tensorPow_mul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U.2, tensorPow_one]
  simp only [kfoldChannel, h, integral_const, probReal_univ, one_smul]

lemma cp_apply {α : Type} [Fintype α] {Φ : Matrix α α ℂ → Matrix α α ℂ}
    (hΦ : IsCompletelyPositive Φ) {X : Matrix α α ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have h := hΦ 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have e : ampliate 1 Φ (X.submatrix Prod.snd Prod.snd) = (Φ X).submatrix Prod.snd Prod.snd := by
    ext p q
    rfl
  rw [e] at h
  have h2 := h.submatrix (fun a : α => ((0 : Fin 1), a))
  simpa [submatrix_submatrix] using h2

/-- A relative-error design has `ε ≥ 0` (apply the second positivity condition to `1`). -/
lemma eps_nonneg (k : ℕ) (ε : ℝ) (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν]
    (hν : IsRelErrDesign k ε ν) (x : Fin k → ι) : 0 ≤ ε := by
  have hY := cp_apply hν.2 (PosSemidef.one (n := Fin k → ι) (R := ℂ))
  simp only [kfold_one] at hY
  have h := hY.dotProduct_mulVec_nonneg (Pi.single x 1)
  simp [mulVec_single, dotProduct_single, Matrix.sub_apply, Matrix.smul_apply, one_apply] at h
  exact_mod_cast h

end A8P1

open A8P1 in
/-- **Proposition 1** (arXiv:2510.18832v2, p. 42, Eq. (C.23)). Let `ν` be a relative-error
`ε`-approximate unitary `k`-design on `U(D)`, `D = D_A D_B`, let `|ψ⟩` be a fixed pure state on
`A ⊗ B` and `σ` any fixed state on `A`. With `ρ = tr_B(U|ψ⟩⟨ψ|U†)` and `U ∼ ν`,
`E_ν[(tr ρσ)^k] ≤ (1 + ε) k! / D_A^k`. -/
theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (ιA × ιB) ℂ)) [IsProbabilityMeasure ν]
    (hν : IsRelErrDesign k ε ν)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν ≤
      (1 + ε) * (k.factorial : ℝ) / (Fintype.card ιA : ℝ) ^ k := by
  obtain ⟨_, h2⟩ := eq_C41_C45 k ε ν hν ψ hψ σ hσ
  obtain ⟨hE1, hE2, hE3⟩ := eq_C39 k ψ hψ σ hσ
  have hne : Nonempty (ιA × ιB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ψ = 0 := by
      ext p
      exact (IsEmpty.false p).elim
    rw [this, norm_zero] at hψ
    norm_num at hψ
  obtain ⟨p⟩ := hne
  have hε : 0 ≤ ε := eps_nonneg k ε ν hν (fun _ => p)
  have hEH := hE1.trans (hE2.trans hE3.le)
  calc ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν
      ≤ (1 + ε) * ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
          ∂(QAdvFew.PoQOracle.Supplement.haarU (ιA × ιB)) := by linarith
    _ ≤ (1 + ε) * ((k.factorial : ℝ) / (Fintype.card ιA : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hEH (by linarith)
    _ = (1 + ε) * (k.factorial : ℝ) / (Fintype.card ιA : ℝ) ^ k := by ring
