-- Prove2me | solution 1 for Liu2026.two_kraus_code
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T14:41:57.813456+00:00
-- url     : https://prove2.me/submissions/239dbd74-282c-4e0f-89a3-14336323244a

import Theorems.hex_22.hex_96.Thm_Liu2026_main_frame
import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
open Liu2026

open Matrix

private lemma splitScalar {n : ℕ} (Q : Matrix (Fin n) (Fin 2) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ScalarOn Q (X + Xᴴ)) (g : ScalarOn Q (Complex.I • (X - Xᴴ))) :
    ∃ z : ℂ, Qᴴ * X * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨((a:ℂ) - Complex.I*b)/2,?_⟩
  rw [Matrix.mul_add,Matrix.add_mul] at ha
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul] at hb
  have e := congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ => (-Complex.I) • Y) hb
  simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at e
  rw [div_eq_inv_mul,mul_smul,sub_smul,← ha]
  rw [sub_eq_add_neg,← neg_smul,← e]
  module
private lemma skewHerm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Complex.I • (X - Xᴴ)).IsHermitian := by
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,neg_smul]; module

theorem solution (n : ℕ) (hn : 5 ≤ n) (E : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (hE : ∑ b, (E b)ᴴ * E b = 1) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧
      ∀ b c : Fin 2, ∃ z : ℂ, Qᴴ * ((E b)ᴴ * E c) * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let X := (E 0)ᴴ * E 1
  let A : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    ![(E 0)ᴴ * E 0, X + Xᴴ, Complex.I • (X - Xᴴ)]
  have hA : ∀ j, (A j).IsHermitian := by
    intro j
    fin_cases j
    · exact Matrix.isHermitian_conjTranspose_mul_self _
    · simp [A,Matrix.IsHermitian,add_comm]
    · exact skewHerm X
  obtain ⟨Q,hQ,h⟩ := main_frame 3 n A hA hn
  obtain ⟨c,hc⟩ := show ScalarOn Q ((E 0)ᴴ * E 0) from h 0
  obtain ⟨z,hz⟩ := splitScalar Q X (h 1) (h 2)
  refine ⟨Q,hQ,?_⟩
  intro b d
  fin_cases b <;> fin_cases d
  · exact ⟨_,hc⟩
  · exact ⟨_,hz⟩
  · refine ⟨star z,?_⟩
    simpa [X,Matrix.conjTranspose_mul,Matrix.mul_assoc] using congrArg Matrix.conjTranspose hz
  · rw [Fin.sum_univ_two] at hE
    refine ⟨1-(c:ℂ),?_⟩
    change Qᴴ * ((E 1)ᴴ * E 1) * Q = _
    rw [show (E 1)ᴴ * E 1 = 1 - (E 0)ᴴ * E 0 by rw [← hE]; abel,
      Matrix.mul_sub, Matrix.sub_mul,Matrix.mul_one,hc,sub_smul,one_smul]
    rw [show Qᴴ * Q = 1 from hQ]

