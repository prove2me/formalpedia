-- Prove2me | Theorems.hex_09.hex_3f.Thm_MixedTomoReduction_theorem_1_7
-- name    : MixedTomoReduction.theorem_1_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:57.887469+00:00
-- url     : https://prove2.me/theorems/093f6488-174e-57a3-a93d-62205ecb7740
-- title:
--   Moments of $\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})$: unbiased, with $\frac r{n^2}\mathrm{SWAP}$
-- statement:
--   Let $n\ge1$, $1\le r\le d$, and let $\rho\in\mathbb C^{d\times d}$ be a state of rank at most $r$. Let $\hat\rho_v=\operatorname{tr}_2(\hat\sigma_v)$ be the output of $\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})$: apply a random purification channel $\Phi^{d,r}_{\mathrm{Purify}}$ to $\rho^{\otimes n}$, run $\mathcal A_{\mathrm{GPS}}$ in dimension $dr$, and trace out the purifying register. Then $\mathbf E[\hat\rho_v]=\rho$, and there is $\mathrm{Lower}_\rho\in\mathrm{SoS}(d)$ with
--   $$\mathbf E[\hat\rho_v\otimes\hat\rho_v]=\frac{n-1}{n}\rho^{\otimes2}+\frac1n(\rho\otimes I_d+I_d\otimes\rho)\cdot\mathrm{SWAP}+\frac r{n^2}\,\mathrm{SWAP}-\mathrm{Lower}_\rho .$$
--
--   It gives an unbiased mixed state estimator with essentially the variance of the debiased Keyl algorithm, at the price of $r$ in place of $\mathbf E[\ell(\boldsymbol\lambda)]$.
--
--   Differences from the source:
--   - generalization: the channel Φ^{d,r}_Purify of Figure 8 → every channel R with IsRPC d r n R (R(ρ^{⊗n}) = E_{|ρ⟩}|ρ⟩⟨ρ|^{⊗n} for every state of rank ≤ r and every purification); reason: the proof uses only the defining property of Theorem 1.1; Φ^{d,r}_Purify satisfies it
--   - generalization: ρ a rank-r state → ρ a state of rank at most r; reason: a state of rank ≤ r has a purification in ℂᵈ ⊗ ℂʳ, which is all the argument uses; rank exactly r is a special case
--   - reading: ρ ∈ ℂ^{d×d} of rank r (no separate range for r) → 1 ≤ r ≤ d; reason: a rank-r state of ℂ^{d×d} has 1 ≤ r ≤ d
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 7, Theorem 1.7 (restated as Theorem 6.1, proof pp. 36–37)

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.7 (p. 7): `Mix(A_GPS)` is unbiased, with second moment
`(n−1)/n ρ^{⊗2} + (1/n)(ρ ⊗ I + I ⊗ ρ) SWAP + (r/n²) SWAP − Lower_ρ`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_7 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (hn : 1 ≤ n)
    (R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n)) (hR : IsRPC d r n R)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (hrank : ρ.rank ≤ r) :
    hayashiMean n (R (tensorPower n ρ)) (fun v => traceB1 (gpsEst n v)) = ρ ∧
    ∃ Lower ∈ SoS (Fin d),
      hayashiMean n (R (tensorPower n ρ))
          (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((r : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by sorry

end MixedTomoReduction
