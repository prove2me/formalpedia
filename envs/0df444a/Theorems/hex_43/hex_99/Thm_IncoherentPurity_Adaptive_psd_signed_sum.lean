-- Prove2me | Theorems.hex_43.hex_99.Thm_IncoherentPurity_Adaptive_psd_signed_sum
-- name    : IncoherentPurity.Adaptive.psd_signed_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:53.025337+00:00
-- url     : https://prove2.me/theorems/4399e9c3-f95a-5ac5-8ef4-a113f09413f7
-- title:
--   Norm bounds for positive-type increments
-- statement:
--   **Norm bounds for positive-type increments.**
--
--   Let $(B_j)$ be an orthonormal basis of the traceless Hermitian $d\times d$ matrices, and write $M_z=\sum_jz_jB_j$. Let $T$ be a finite index set and let $z_i\in\mathbb R^{d^2-1}$, for $i\in T$, satisfy
--   $$I+M_{z_i}\succeq0,$$
--   so that $z_i$ is the coordinate vector of $d\sigma_i-I$ for a density matrix $\sigma_i$. Then:
--
--   1. $|z_i|\le d$ for every $i\in T$;
--   2. for every $S\subseteq T$ and all coefficients $|b_i|\le1$,
--   $$\Bigl|\sum_{i\in S}b_iz_i\Bigr|\le\Bigl|\sum_{i\in T}z_i\Bigr|+2|T|\sqrt d .$$
--
--   The second bound shows that signed partial sums of such increments are controlled by the full sum. This is the input to the bootstrapping argument of Chen–Huang–Li–Liu.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.12 (p.20)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Lemma 6.12 (p.20) and the bound `‖d zz† - I‖_F ≤ d`: if `I + Σ zᵢⱼ Bⱼ ⪰ 0` (i.e.
`zᵢ` encodes `dσᵢ - I` for a density matrix `σᵢ`), then `|zᵢ| ≤ d` and every signed partial sum
with coefficients in `[-1,1]` satisfies `‖Σ_S bᵢ zᵢ‖ ≤ ‖Σ_T zᵢ‖ + 2|T|√d`
(PSD monotonicity of the Frobenius norm plus `‖I‖_F = √d`). -/
theorem psd_signed_sum {d : ℕ} (E : Encoding d) (z : ℕ → Vec (gaussDim d)) (T : Finset ℕ)
    (hz : ∀ i ∈ T, ((1 : Op d) + perturbation E (z i)).PosSemidef) :
  (∀ i ∈ T, normSq (z i) ≤ (d : ℝ) ^ 2) ∧
  ∀ S ⊆ T, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) →
    Real.sqrt (normSq (∑ i ∈ S, b i • z i)) ≤
      Real.sqrt (normSq (∑ i ∈ T, z i)) + 2 * T.card * Real.sqrt d := by
  sorry

end IncoherentPurity.Adaptive
