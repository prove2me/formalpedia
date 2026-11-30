-- Prove2me | Theorems.hex_44.hex_ae.Thm_NullConeAreaSpread_complete_born_score
-- name    : NullConeAreaSpread.complete_born_score
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:48.12605+00:00
-- url     : https://prove2.me/theorems/44aeeab3-bb5d-4b0e-9b77-2c7271507edb
-- title:
--   Complete-basis Born-weighted preparation score
-- statement:
--   Let $F\colon H\to K$ be continuous and complex-linear between complex Hilbert spaces, with a finite orthonormal basis $(b_i)$ of $K$. For a test vector $\psi\in H$ and normalization $Z>0$, write $v_i=F^*b_i$. Then
--
--   $$
--   \sum_i \frac{\|v_i\|^2}{Z}\frac{|\langle\psi,v_i\rangle|^2}{\|v_i\|^2}=\frac{\|F\psi\|^2}{Z}.
--   $$
--
--   A zero column contributes zero. The identity computes the total Born-weighted adjoint-column score from the forward column.
-- source:
--   Original Prove2Me area-spread calculation motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.20), https://arxiv.org/html/2611.34924v1#S5.E20.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
open scoped BigOperators

theorem NullConeAreaSpread.complete_born_score {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]  [CompleteSpace H] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (F : H →L[ℂ] K)
    (b : OrthonormalBasis ι ℂ K) (ψ : H) {Z : ℝ} (hZ : 0 < Z) :
    (∑ i, (‖F.adjoint (b i)‖^2 / Z) * (‖inner ℂ ψ (F.adjoint (b i))‖^2 / ‖F.adjoint (b i)‖^2)) =
      ‖F ψ‖^2 / Z := by sorry
