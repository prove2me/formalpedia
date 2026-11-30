-- Prove2me | Theorems.hex_44.hex_20.Thm_NullConeGravity_finite_cutoff_clock_resolvent
-- name    : NullConeGravity.finite_cutoff_clock_resolvent
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:03:08.183993+00:00
-- url     : https://prove2.me/theorems/4420cb8a-ab80-4bf0-87e0-f2853ad3e324
-- title:
--   The unique variational resolvent of the fixed-area cutoff gravitational clock
-- statement:
--   Let $Q_k$ be the ordered clock quadratic form on the fixed-area sector of Eqs. (4.24)–(4.27), and let $D$ be the range of the square root of the total angular density. Assume $0\le\epsilon<1$, a finite focusing cutoff $k\ge0$, a scale $L>0$, and a normalized incoming state $\Omega$.
--
--   There is a unique minimizer $r\in D$ of $F(v)=\|v-\Omega\|^2+Q_k[v]/L$. For every $v\in D$ it satisfies the integrated identity of Eq. (C.12),
--   $$F(v)=1-\operatorname{Re}\langle\Omega,r\rangle+\|v-r\|^2+Q_k[v-r]/L.$$
--   Thus equality $F(v)=F(r)$ holds precisely at $v=r$. The theorem constructs the finite-cutoff state used in the growing-cutoff overlap estimate and the conditional density theorem.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Appendix C.2, Eqs. (C.11) and (C.12), with the ordered quadratic form of Eq. (4.27). https://arxiv.org/html/2611.34924v1#A3.E12

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm

open MeasureTheory NullConeGravity

theorem NullConeGravity.finite_cutoff_clock_resolvent
    {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (k L : ℝ) (hk : 0 ≤ k) (hL : 0 < L) (Ω : H) (hΩ : ‖Ω‖ = 1) :
    ∃ r : D.formDomain,
      (∀ y : D.formDomain, ‖(y : H) - Ω‖ ^ 2 + cutoffClockForm D k y / L =
        (1 - (inner ℂ Ω (r : H)).re) + ‖(y : H) - (r : H)‖ ^ 2 +
          cutoffClockForm D k (y - r) / L) ∧
      (∀ y : D.formDomain,
        let F := fun v : D.formDomain => ‖(v : H) - Ω‖ ^ 2 + cutoffClockForm D k v / L
        F r ≤ F y ∧ (F y = F r ↔ y = r)) := by sorry
