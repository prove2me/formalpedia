-- Prove2me | Theorems.hex_42.hex_51.Thm_CatalyticLorenzRE_eq_B17
-- name    : CatalyticLorenzRE.eq_B17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:41.20068+00:00
-- url     : https://prove2.me/theorems/4251b33a-8e46-5cda-a125-a90a38cc16f0
-- title:
--   Eq. (B.17) — (1/ln 2)|∫(h − k)/γ| ⩽ (δ/ln 2)(1 + ln(R/δ)) for admissible curves vanishing beyond R
-- statement:
--   **Eq. (B.17).** Let $h,k$ be admissible curves vanishing for $\gamma\ge R$, and $\delta=\|h-k\|_\infty\in(0,1]$. Then $\gamma\mapsto(h(\gamma)-k(\gamma))/\gamma$ is integrable on $(0,\infty)$ and $\frac1{\ln2}\left|\int_0^\infty\frac{h(\gamma)-k(\gamma)}\gamma d\gamma\right|\le\frac\delta{\ln2}\left[1+\ln(R/\delta)\right]$.
--
--   Differences from the source:
--   - encoding: ‖f‖∞ = sup_{γ⩾0} |f(γ)| (9) → `supNorm f = ⨆ γ : Ici 0, |f γ|` (real supremum); reason: every function it is applied to here is bounded (curves take values in [0,1]), so the real supremum is the paper's
--   - generalization: the bound (B.17), the integral converging → adds the conjunct that (h − k)/γ is integrable on (0,∞); reason: the convergence the paper uses is stated, so the Bochner integral is the paper's integral; the bound is unchanged
--   - encoding: R with curves vanishing for γ ⩾ R (R ⩾ 1 by Definition 1) → no hypothesis R ⩾ 1; reason: admissible curves are positive on [0,1), so R ⩾ 1 is forced; nothing is excluded
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (B.17), p. 14

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (B.17)** (arXiv:2607.01712v4, Eq. (B.17), p. 14). For admissible curves `h, k` vanishing
for `γ ⩾ R` with `δ = ‖h - k‖∞ ∈ (0, 1]`, the entropy integrand is integrable and
`(1/ln 2) |∫₀^∞ (h(γ) - k(γ))/γ dγ| ⩽ (δ/ln 2)(1 + ln(R/δ))`. -/
theorem eq_B17 (h k : ℝ → ℝ) (R : ℝ) (hh : IsAdmissible h) (hk : IsAdmissible k)
    (hhR : VanishesFrom h R) (hkR : VanishesFrom k R)
    (hδ0 : 0 < supNorm (fun γ => h γ - k γ)) (hδ1 : supNorm (fun γ => h γ - k γ) ≤ 1) :
    IntegrableOn (fun γ => (h γ - k γ) / γ) (Set.Ioi 0) ∧
    1 / Real.log 2 * |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ| ≤
      supNorm (fun γ => h γ - k γ) / Real.log 2 *
        (1 + Real.log (R / supNorm (fun γ => h γ - k γ))) := by sorry

end CatalyticLorenzRE
