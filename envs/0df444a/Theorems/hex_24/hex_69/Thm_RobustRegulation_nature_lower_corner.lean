-- Prove2me | Theorems.hex_24.hex_69.Thm_RobustRegulation_nature_lower_corner
-- name    : RobustRegulation.nature_lower_corner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:19.232327+00:00
-- url     : https://prove2.me/theorems/2469046d-30c6-57c1-aa52-794fb205c75a
-- title:
--   Nature's contraction toward the lower corner gives an $negative$-selected conditional mean
-- statement:
--   Let $\Theta=\prod_{i=1}^d[\underline\theta_i,\overline\theta_i]$ be the type rectangle of Kang's *Prices vs. Quantities: Robust Regulation*, with type law $F$ having a density $f$ that is strictly positive on $\Theta$ and zero outside, and let $\mu\ge0$. Write \underline\theta for the lower corner of $\Theta$ and, for a ratio $l\in(0,1]$, let
--   $$T_l(\theta)=\underline\theta+l\,(\theta-\underline\theta)$$
--   be the contraction of $\Theta$ toward that corner.
--
--   **Claim.** There is a conditional mean $m:\Theta\to\mathbb R_+$ (measurable, $F$-integrable, with $\mathbb E_F[m]=\mu$) in the negative-selection set, that is,
--   $$\mathbb E_F[(m-\mu)\phi]\le 0\quad\text{for every bounded measurable coordinatewise nondecreasing }\phi,$$
--   such that for every $F$-a.e. strongly measurable $\phi:\Theta\to\mathbb R$, the composite $\phi\circ T_l$ is again $F$-a.e. strongly measurable and
--   $$\mathbb E_F[m(\theta)\phi(\theta)]=\mu\,\mathbb E_F\big[\phi(T_l(\theta))\big].$$
--
--   Concretely $m=\mu\,\frac{d(T_l)_\#F}{dF}$, which for $l=1/n$ is the paper's $m_n(\theta)=\mu n^d\frac{f(\underline\theta+n(\theta-\underline\theta))}{f(\theta)}\mathbf 1_{\theta\in B_n}$. Nature uses it to concentrate marginal externality on types near the lower corner; for a nondecreasing allocation $q$, the right-hand side converges to $\mu$ times the essential infimum of $q$ as $l\to0$.
--
--   **Formalization Note.** `InSelectionSet E μ .negative m` bundles membership in $\mathcal M_0$ (measurability, integrability, mean $\mu$) with the covariance inequality against every bounded measurable `MonotoneOn` test function on $\Theta$.
-- source:
--   Zi Yang Kang, Prices vs. Quantities: Robust Regulation, arXiv:2603.15832v2 (2026), the proof of Theorem 1, printed pp. 12-13 (PDF pp. 13-14), sequence m_n and footnote 8 (m_n is in M_-). The paper uses l = 1/n; the statement allows any contraction ratio l in (0,1].

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation
theorem nature_lower_corner (E : TypeEnvironment) (μ : ℝ) (hμ : 0 ≤ μ) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l ≤ 1) :
    ∃ m : ConditionalMean E, InSelectionSet E μ .negative m ∧
      ∀ φ : TypeVector E.d → ℝ, AEStronglyMeasurable φ E.F →
        AEStronglyMeasurable (fun θ => φ (E.lower + l • (θ - E.lower))) E.F ∧
        ∫ θ, (m θ : ℝ) * φ θ ∂E.F = μ * ∫ θ, φ (E.lower + l • (θ - E.lower)) ∂E.F := by sorry
end RobustRegulation
