-- Prove2me | Theorems.hex_11.hex_89.Thm_SFTvsICL_proposition_f_2
-- name    : SFTvsICL.proposition_f_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:05.660401+00:00
-- url     : https://prove2.me/theorems/11893325-4aea-5186-87c9-6cbba748f92a
-- title:
--   Proposition F.2 — closed forms of H*_SFT, H*_ICL and H*_sep
-- statement:
--   Under the errors (4.2), $\alpha=1$, $\bar h(R,p)=p+R^2$, a feasible type, $0<R_{\rm ICL}<R_{\rm SFT}$ and $p>0$:
--   * $H^*_{\rm SFT}=\big(p+\sqrt{p^2+8\tilde\sigma^2dR_{\rm SFT}}\big)/2$, and it is the only SFT fixed point.
--   * $H$ is the ICL fixed point iff $H\ge p$ and $\max\{0,\sqrt{2\tilde\sigma^2rR_{\rm ICL}/H}-2\tilde\sigma^2R_{\rm ICL}/\zeta\}=\sqrt{H-p}$ (F.5).
--   * $H^*_{\rm ICL}=p$ when $p\ge\bar H=r\zeta^2/(2R_{\rm ICL}\tilde\sigma^2)$.
--   * For $H>0$, $\psi(H)=0$ iff $H=((d-r)\tau+r\zeta)^2/(8\tilde\sigma^2dR_{\rm SFT})$ when $R_{\rm SFT}/R_{\rm ICL}\le((d-r)\tau+r\zeta)^2/(4dr\zeta^2)$, and iff $H=\big((-B+\sqrt{B^2+4C(d-r)\tau})/(2C)\big)^2$ otherwise (F.6). Here $B=2\sqrt2\tilde\sigma(\sqrt{dR_{\rm SFT}}-\sqrt{rR_{\rm ICL}})$ and $C=2\tilde\sigma^2R_{\rm ICL}/\zeta$.
--
--   Differences from the source:
--   - encoding: case condition R_SFT/R_ICL ≤ ((d − r)τ + rζ)²/(4drζ²) → 4drζ²R_SFT ≤ ((d − r)τ + rζ)²R_ICL; reason: equivalent for r > 0; at r = 0 the printed right-hand side is +∞ (first branch), which the multiplied form keeps
--   - reading: 'H*_ICL is the root of (F.5)', 'H*_sep = (F.6)' → characterizations: H is the ICL fixed point iff H ≥ p and (F.5) holds; for H > 0, H is a root of ψ iff H equals (F.6); reason: the fixed point and the root are unique (Theorem 4.3), so these characterize them; existence is Theorem 4.3
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition F.2, p. 61

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open scoped NNReal

/-- **Proposition F.2** (arXiv:2607.14371v1, p. 61). Under the errors (4.2), `α = 1` and
`h̄(R, p) = p + R²` (homogeneous users, `0 < R_ICL < R_SFT`, `p > 0`):
* the SFT fixed point is unique: `H*_SFT = (p + √(p² + 8σ̃²dR_SFT))/2`;
* `H*_ICL` is the root of `max{0, √(2σ̃²rR_ICL/H) − 2σ̃²R_ICL/ζ} = √(H − p)` (F.5) (`H ≥ p`), and
  `H*_ICL = p` when `p ≥ H̄ = rζ²/(2R_ICLσ̃²)`;
* the positive root of `ψ` is `H*_sep = ((d − r)τ + rζ)²/(8σ̃²dR_SFT)` if
  `R_SFT/R_ICL ≤ ((d − r)τ + rζ)²/(4drζ²)` (written `4drζ² R_SFT ≤ ((d − r)τ + rζ)² R_ICL`), and
  `H*_sep = ((−B + √(B² + 4C(d − r)τ))/(2C))²` otherwise (F.6), with
  `B = 2√2 σ̃(√(dR_SFT) − √(rR_ICL))`, `C = 2σ̃²R_ICL/ζ`. -/
theorem proposition_f_2 (t : UserType) (ht : IsFeasibleType t) (RI RS p : ℝ) (hRI : 0 < RI)
    (hRS : RI < RS) (hp : 0 < p) :
    (∀ H : ℝ, IsWithinFixedPt t RI RS p .SFT H ↔
        H = (p + Real.sqrt (p ^ 2 + 8 * t.sigt ^ 2 * t.d * RS)) / 2) ∧
    (∀ H : ℝ, IsWithinFixedPt t RI RS p .ICL H ↔
        (p ≤ H ∧ max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * RI / H) - 2 * t.sigt ^ 2 * RI / t.zeta) =
          Real.sqrt (H - p))) ∧
    (t.r * t.zeta ^ 2 / (2 * RI * t.sigt ^ 2) ≤ p → IsWithinFixedPt t RI RS p .ICL p) ∧
    (∀ H : ℝ, 0 < H → (IsSepRoot t RI RS H ↔
      H = if 4 * t.d * t.r * t.zeta ^ 2 * RS ≤ ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 * RI then
          ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (8 * t.sigt ^ 2 * t.d * RS)
        else
          ((-(2 * Real.sqrt 2 * t.sigt * (Real.sqrt (t.d * RS) - Real.sqrt (t.r * RI))) +
              Real.sqrt ((2 * Real.sqrt 2 * t.sigt * (Real.sqrt (t.d * RS) - Real.sqrt (t.r * RI))) ^ 2 +
                4 * (2 * t.sigt ^ 2 * RI / t.zeta) * ((t.d - t.r) * t.tau))) /
            (2 * (2 * t.sigt ^ 2 * RI / t.zeta))) ^ 2)) := by sorry

end SFTvsICL
