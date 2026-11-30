-- Prove2me | Theorems.hex_45.hex_9b.Thm_RGGThreshold_rbp_coord
-- name    : RGGThreshold.rbp_coord
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:42.618974+00:00
-- url     : https://prove2.me/theorems/459b4306-b9e7-43cd-9d25-55cee05495d6
-- title:
--   One revealed coordinate of Setup ($\star$): conditional moments
-- statement:
--   There are constants $C,B,N$ such that the following holds. Let $n\ge N$, $1/n\le p\le 1/3$, $d\ge n^2$, and let $\tau$ satisfy $\Pr[y_1\ge\tau]=p$ for $y$ uniform on $S^{d-1}$. Let $0\le v<n$, $m=d-v$, and let $\rho\in(0,1]$, $\rho_v>0$, $c\in\mathbb R$ satisfy
--   $$\big|\rho^2-(1-v/d)\big|,\ \big|\rho_v^2-(1-v/d)\big|,\ |c|\ \le\ \varepsilon:=\frac{10\sqrt{n\log n}}{d}.$$
--   Let $E$ be a proposition (edge or non-edge), $\lambda=a/p$ if $E$ holds and $\lambda=-a/(1-p)$ otherwise ($a=\phi(z_p)$, $z_p=\Phi^{-1}(1-p)$), and let $x$ be the first coordinate of a uniform point of $S^{m-1}$ conditioned on the event $A=\{\tau\le c+x\rho\rho_v\}$ if $E$ holds, resp. its complement otherwise. Then $A$ has positive probability, and the truncated coordinate $u=x\rho\,\mathbf 1\{|x\rho|\le 10\sqrt{\log d/d}\}$ satisfies
--   $$\Big|\mathbb E u-\frac{\lambda}{\sqrt d}-\lambda(z_p-\lambda)c\Big|\le\frac{C(\log n)^B n}{d^{3/2}},\qquad \Big|\mathbb E u^2-\frac{1+z_p\lambda}{d}\Big|\le\frac{C(\log n)^B\sqrt n}{d^{3/2}},\qquad \mathbb E u^4\le\frac{C(\log n)^B}{d^2}.$$
--
--   This is the one-coordinate content of Proposition 6.1 of the source: in Setup $(\star)$, $\rho=r_i(v)$, $\rho_v=r_v(v)$ are the residual lengths and $c=\langle\pi_v(w_i),\pi_v(w_v)\rangle$, and the event $A$ is the event that the geometric graph agrees with $H$ on the pair $\{v,i\}$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 4.6 and proof of Proposition 6.1, pp.13–22

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory

namespace RGGThreshold

theorem rbp_coord : ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, 1 / (n : ℝ) ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, (n : ℝ) ^ 2 ≤ d → ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ v : ℕ, v < n → ∀ ρ ρv c : ℝ, 0 < ρ → ρ ≤ 1 → 0 < ρv →
    |ρ ^ 2 - (1 - (v : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    |ρv ^ 2 - (1 - (v : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    |c| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    ∀ (E : Prop) (ℓ : ℝ), (E → ℓ = aCoef p / p) → (¬ E → ℓ = -(aCoef p / (1 - p))) →
    sphMarg (d - v) {x | τ ≤ c + x * ρ * ρv ↔ E} ≠ 0 ∧
    |(∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0)
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) -
      (ℓ / Real.sqrt d + ℓ * (zp p - ℓ) * c)| ≤ C * Real.log n ^ B * n / (d * Real.sqrt d) ∧
    |(∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0) ^ 2
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) -
      (1 + zp p * ℓ) / d| ≤ C * Real.log n ^ B * Real.sqrt n / (d * Real.sqrt d) ∧
    (∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0) ^ 4
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) ≤
      C * Real.log n ^ B / (d : ℝ) ^ 2 := by sorry

end RGGThreshold
