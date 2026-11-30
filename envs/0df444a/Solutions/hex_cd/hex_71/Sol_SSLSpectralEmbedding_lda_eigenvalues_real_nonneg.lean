-- Prove2me | solution 1 for SSLSpectralEmbedding.lda_eigenvalues_real_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:25:53.637534+00:00
-- url     : https://prove2.me/submissions/f8aa8bf9-2ea4-4eae-87eb-a6f4768763c1

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N D C : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → Fin C)
    (hw : (withinScatter X y).det ≠ 0)
    (S : Matrix (Fin D) (Fin D) ℝ) (hS : S.PosDef) (hSS : S * S = (withinScatter X y)⁻¹) :
    ((withinScatter X y)⁻¹ * betweenScatter X y).charpoly = (S * betweenScatter X y * S).charpoly ∧
    (S * betweenScatter X y * S).IsHermitian ∧
    ∀ μ : ℂ, (((withinScatter X y)⁻¹ * betweenScatter X y).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
      μ.im = 0 ∧ 0 ≤ μ.re := by
  classical
  let A : Matrix (Fin C) (Fin N) ℝ := fun c i => if y i = c then 1 else 0
  let w := fun c : Fin C => 1 / ((Finset.univ.filter fun i => y i = c).card : ℝ)
  have hw' : ∀ c, 0 ≤ w c := by intro c; dsimp [w]; positivity
  have hfac : ldaRelation y = Aᴴ * diagonal w * A := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    simp only [A, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : y i = y j
    · simp [ldaRelation, Matrix.mul_apply, Matrix.mul_diagonal, A, w, h]
    · simp [ldaRelation, Matrix.mul_apply, Matrix.mul_diagonal, A, w, h, Ne.symm h]
  have hg : (ldaRelation y).PosSemidef := hfac ▸ (PosSemidef.diagonal hw').conjTranspose_mul_mul_same A
  have hb : (betweenScatter X y).PosSemidef := by
    simpa [betweenScatter, Matrix.conjTranspose_eq_transpose_of_trivial] using hg.conjTranspose_mul_mul_same X
  have hp := hb.conjTranspose_mul_mul_same S
  rw [hS.isHermitian.eq] at hp
  have he : ((withinScatter X y)⁻¹ * betweenScatter X y).charpoly = (S * betweenScatter X y * S).charpoly := by
    rw [← hSS, Matrix.mul_assoc, Matrix.charpoly_mul_comm S]
  refine ⟨he, hp.1, ?_⟩
  intro μ hμ
  rw [he, hp.1.charpoly_eq] at hμ
  simp [Polynomial.IsRoot, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, hi⟩ := hμ
  rw [sub_eq_zero.mp hi]
  simpa using hp.eigenvalues_nonneg i

end SSLSpectralEmbedding
