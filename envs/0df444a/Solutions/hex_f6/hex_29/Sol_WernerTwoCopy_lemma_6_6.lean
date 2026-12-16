-- Prove2me | solution 1 for WernerTwoCopy.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:41:56.204836+00:00
-- url     : https://prove2.me/submissions/bda81364-1e93-40b5-94b7-c3ff2d4c8737

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder
open WernerTwoCopy


private theorem four_marginals {A B : Type*} [Fintype A] [Fintype B]
    (ψ χ ϕ ζ : A × B → ℂ) :
    (tr1 (outer ψ χ) * tr1 (outer ϕ ζ)).trace =
      (tr2 (outer ψ ζ) * tr2 (outer ϕ χ)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tr1, tr2, outer,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul_sum]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem four_inner {A B : Type*} [Fintype A] [Fintype B]
    (u v s t : A × B → ℂ) :
    frobInner (tr1 (outer u v)) (tr1 (outer s t)) =
      frobInner (tr2 (outer t v)) (tr2 (outer s u)) := by
  have h₁ : (tr1 (outer u v))ᴴ = tr1 (outer v u) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, tr1, outer, Matrix.vecMulVec_apply,
      Pi.star_apply, star_sum, star_mul, star_star]
  have h₂ : (tr2 (outer t v))ᴴ = tr2 (outer v t) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, tr2, outer, Matrix.vecMulVec_apply,
      Pi.star_apply, star_sum, star_mul, star_star]
  unfold frobInner
  rw [h₁, h₂]
  exact four_marginals v u s t

theorem solution (d1 d2 : ℕ) :
    (∀ ψ χ ϕ ζ : Fin d1 × Fin d2 → ℂ,
      (tr1 (outer ψ χ) * tr1 (outer ϕ ζ)).trace = (tr2 (outer ψ ζ) * tr2 (outer ϕ χ)).trace) ∧
    (∀ u v s t : Fin d1 × Fin d2 → ℂ,
      frobInner (tr1 (outer u v)) (tr1 (outer s t)) = frobInner (tr2 (outer t v)) (tr2 (outer s u))) ∧
    (∀ u v s t : Fin d1 × Fin d2 → ℂ,
      frobInner (tr2 (outer u v)) (tr2 (outer s t)) = frobInner (tr1 (outer t v)) (tr1 (outer s u))) := by
  exact ⟨four_marginals, four_inner, fun u v s t => (four_inner t v s u).symm⟩
