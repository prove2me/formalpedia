-- Prove2me | Theorems.hex_28.hex_20.Thm_SpecBeyondKW_lemma_4_5
-- name    : SpecBeyondKW.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:54.239382+00:00
-- url     : https://prove2.me/theorems/2820418e-8b61-53cd-a930-11a842c997b3
-- title:
--   Lemma 4.5 — Σ z^ℓ tr(Π_sym A^{⊗ℓ}) = det(I − zA)⁻¹
-- statement:
--   Let $A$ be Hermitian on $\mathbb C^D$. For any $z$ with $|z|<1/\|A\|_\infty$, $\sum_{\ell\ge0}z^\ell\,\mathrm{tr}(\Pi_{sym}^{(\ell,D)}A^{\otimes\ell})=\det(I-zA)^{-1}$.
--
--   Differences from the source:
--   - encoding: |z| < 1/‖A‖_∞ → |z|·‖A‖_∞ < 1; reason: the same condition; with A = 0 every z is allowed (1/0 = ∞), which Lean’s 1/0 = 0 would exclude
--   - generalization: z (a real parameter in the application z = t/n) → z ∈ ℂ, HasSum in ℂ; reason: the proof is the geometric series in each eigenvalue, valid for complex z; real z is a special case
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 4.5, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 4.5** (computation of a power series), arXiv:2607.27117v1, p. 27. For a Hermitian `A` on `ℂ^D` and every
`z` with `|z| < 1/‖A‖_∞`, `Σ_{ℓ ≥ 0} z^ℓ tr(Π_sym^{(ℓ,D)} A^{⊗ℓ}) = det(I − zA)⁻¹`. The radius
condition is written `|z| · ‖A‖_∞ < 1` (every `z` when `A = 0`), `z` is complex, and the series
converges (`HasSum`) in `ℂ`. `Π_sym^{(ℓ,D)} = (1/ℓ!) Σ_π P(π)` is the published `symProjector`. -/
theorem lemma_4_5 (D : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.IsHermitian) (z : ℂ)
    (hz : ‖z‖ * opNorm A < 1) :
    HasSum (fun ℓ : ℕ => z ^ ℓ * (symProjector (Fin D) ℓ * tensorPower ℓ A).trace)
      ((1 - z • A).det)⁻¹ := by sorry

end SpecBeyondKW
