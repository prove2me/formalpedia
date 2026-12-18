-- Prove2me | Theorems.hex_29.hex_a1.Thm_RobustTrust_psi_solution_unique_in_D
-- name    : RobustTrust.psi_solution_unique_in_D
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:06.989637+00:00
-- url     : https://prove2.me/theorems/29a155f3-edf3-540a-916e-f54dfecea0b8
-- title:
--   Uniqueness of the solution of (8)–(9) in $D$
-- statement:
--   Let $\tau$ be a continuous density, strictly positive on $[0,1]$, and let $V$ be integrable on $[0,1]$ with $V>0$ on $(0,1)$ (in the paper $V=U''$). For $\underline\mu\le\bar\mu$ write $b=b(\underline\mu,\bar\mu)=\int_{\underline\mu}^{\bar\mu}xV(x)\,dx\big/\int_{\underline\mu}^{\bar\mu}V(x)\,dx$ for the cutoff (7) (with $b(\mu,\mu)=\mu$), and
--
--   $$\Psi_1=\alpha\int_0^{\underline\mu}(x-\underline\mu)\tau(x)\,dx+(1-\alpha)\int_b^1(x-\underline\mu)\tau(x)\,dx,\qquad \Psi_2=\alpha\int_{\bar\mu}^1(x-\bar\mu)\tau(x)\,dx+(1-\alpha)\int_0^b(x-\bar\mu)\tau(x)\,dx.$$
--
--   The equations $\Psi_1=\Psi_2=0$ are equivalent to the first-order conditions (8)–(9).
--
--   **Statement.** Let $1/2\le\alpha<1$ and let $D=\{(\underline\mu,\bar\mu):\underline\mu\in[0,\mu_0],\ \bar\mu\in[\mu_0,1]\}$. Then the system $\Psi_1=\Psi_2=0$ has at most one solution in $D$.
--
--   This is the uniqueness step of the proof of Proposition 1, which the paper derives from the Gale–Nikaido theorem. Together with existence, it identifies the optimal trust interval as the unique solution of (8)–(9).
--
--   **Formalization Note.** Each product is parenthesized explicitly. $\mu_0$ is an arbitrary real number here; membership in $D$ only uses $0\le\underline\mu\le\bar\mu\le1$.
-- source:
--   Dworczak–Smolin, Robust Trust, arXiv:2602.09490v3, Appendix A.6 (Proof of Proposition 1), pp. 62–63 (PDF 63–64): 'there exists at most one solution to the equation −Ψ(µ̲, µ̄) = (0, 0)' on D

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory Set

namespace RobustTrust
theorem psi_solution_unique_in_D (dens V : ℝ → ℝ) (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x)
    (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x)
    (α x₀ : ℝ) (hα : 1 / 2 ≤ α) (hα1 : α < 1) (p q : ℝ × ℝ) (hp : p ∈ rectD x₀) (hq : q ∈ rectD x₀)
    (hp1 : ((α * (∫ x in (0 : ℝ)..p.1, (x - p.1) * dens x)) +
        (1 - α) * (∫ x in (cutoffB V p.1 p.2)..1, (x - p.1) * dens x) = 0)) (hp2 : ((α * (∫ x in p.2..1, (x - p.2) * dens x)) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V p.1 p.2), (x - p.2) * dens x) = 0))
    (hq1 : ((α * (∫ x in (0 : ℝ)..q.1, (x - q.1) * dens x)) +
        (1 - α) * (∫ x in (cutoffB V q.1 q.2)..1, (x - q.1) * dens x) = 0)) (hq2 : ((α * (∫ x in q.2..1, (x - q.2) * dens x)) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V q.1 q.2), (x - q.2) * dens x) = 0)) :
    p = q := by sorry
end RobustTrust
