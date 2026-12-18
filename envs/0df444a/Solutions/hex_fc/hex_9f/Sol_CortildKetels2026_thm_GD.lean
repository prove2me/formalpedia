-- Prove2me | solution 1 for CortildKetels2026.thm_GD
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:21:35.815487+00:00
-- url     : https://prove2.me/submissions/aa081665-faa7-4b4d-be20-6a01cfea7e75

import Theorems.hex_53.hex_68.Thm_CortildKetels2026_gd_step
import Theorems.hex_f0.hex_aa.Thm_CortildKetels2026_rate_vs_sc

open CortildKetels2026
open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k ∧ γ k < 2 / L) (x₀ : E) (K : ℕ) :
    f (gdIter f γ x₀ K) - (⨅ y, f y) ≤ (∏ k ∈ Finset.range K, gdRate L μ (γ k)) * (f x₀ - ⨅ y, f y) := by
  induction K with
  | zero => simp [gdIter]
  | succ k ih =>
    obtain ⟨hpos, hlt⟩ := hγ k
    have hrate : 0 ≤ gdRate L μ (γ k) := (sq_nonneg _).trans
      (rate_vs_sc L μ (γ k) hμ hμL hpos ((lt_div_iff₀ (hμ.trans hμL)).mp hlt)).1
    rw [gdIter, Finset.prod_range_succ]
    refine (gd_step f L μ (γ k) hf hPL hμ hμL hpos hlt (gdIter f γ x₀ k)).trans ?_
    exact (mul_le_mul_of_nonneg_left ih hrate).trans_eq (by ring)
