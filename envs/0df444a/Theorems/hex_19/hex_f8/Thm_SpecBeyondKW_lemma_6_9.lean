-- Prove2me | Theorems.hex_19.hex_f8.Thm_SpecBeyondKW_lemma_6_9
-- name    : SpecBeyondKW.lemma_6_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:07.055284+00:00
-- url     : https://prove2.me/theorems/19f89712-2dcb-5af2-b91e-876ce1e97716
-- title:
--   Lemma 6.9 — row sums of |⟨vᵢ|(ρ − ρ̂)|vⱼ⟩|² over min(i,j) = m (corrected: positive part of α̂_m)
-- statement:
--   Assume the relative error bound holds, and let $|v_1\rangle,\dots,|v_d\rangle$ be eigenvectors of $\hat\rho$ ordered by decreasing eigenvalue $\hat\alpha_1\ge\dots\ge\hat\alpha_d$. Then for every $m\in[d]$,
--   $$\sum_{i,j\in[d],\ \min(i,j)=m}|\langle v_i|(\rho-\hat\rho)|v_j\rangle|^2\le2(C')^2\frac dn\Big(\max(\hat\alpha_m,0)+\frac dn\Big),\qquad C'=C\sqrt{C^2+2}.$$
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS), "conditioned on the relative error bound" with the constant C of Theorem 4.8 → any Hermitian matrix ρ̂ with RelErr C n ρ ρ̂, for every constant C; reason: the proof uses only these properties; every output of Mix(A_GPS) on the event of Theorem 4.8 has them (C = 432)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - encoding: n copies → 0 < n; reason: the bound divides by n
--   - correction: α̂_m + d/n → max(α̂_m, 0) + d/n; reason: the proof applies Corollary 4.10, whose printed form needs ⟨w|ρ̂|w⟩ ≥ 0; as printed the claim fails when α̂_m < 0: d = n = 1, ρ = (1), ρ̂ = (−1) satisfies the relative error bound with C = 2 (|−2| ≤ 2√2) but the left side is 4 and the printed right side 0 (DISPROOF.md); the corrected bound follows from the corrected Corollary 4.10 and suffices for Lemma 6.6 and Proposition 6.11, where α̃_m ≥ max(α̂_m, 0)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 6.9, p. 53 (PDF 53)

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 6.9** (corrected), arXiv:2607.27117v1, p. 53. Let `ρ ∈ ℂ^{d×d}` be a mixed state and `ρ̂` Hermitian (the
output of `Mix(A_GPS)`) with eigenvectors `|v₁⟩, …, |v_d⟩` ordered by non-increasing eigenvalue
`α̂₁ ≥ ⋯ ≥ α̂_d` (any such ordered eigenbasis). Assume the relative error bound holds with constant
`C` and let `C′ = C √(C² + 2)`. Then for every `m ∈ [d]`,
`Σ_{i,j ∈ [d], min(i,j) = m} |⟨vᵢ|(ρ − ρ̂)|vⱼ⟩|² ≤ 2 (C′)² (d/n) (max(α̂_m, 0) + d/n)`.
The paper prints `α̂_m` in place of `max(α̂_m, 0)`; that version fails when `α̂_m < 0`
(e.g. `d = n = 1`, `ρ = 1`, `ρ̂ = −1`, `C = 2`). -/
theorem lemma_6_9 (C : ℝ) (d n : ℕ) (hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (v : Fin d → Fin d → ℂ) (hv : IsOrderedEigenbasis ρhat v) (m : Fin d) :
    ∑ i, ∑ j, (if min i j = m then ‖braket (v i) (ρ - ρhat) (v j)‖ ^ 2 else 0) ≤
      2 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 * (d / n : ℝ) * (max (spec ρhat m) 0 + d / n) := by sorry

end SpecBeyondKW
