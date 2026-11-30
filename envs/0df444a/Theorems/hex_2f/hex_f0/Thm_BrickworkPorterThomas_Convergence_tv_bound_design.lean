-- Prove2me | Theorems.hex_2f.hex_f0.Thm_BrickworkPorterThomas_Convergence_tv_bound_design
-- name    : BrickworkPorterThomas.Convergence.tv_bound_design
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:41.561036+00:00
-- url     : https://prove2.me/theorems/2ff0ea7b-4f77-4e92-b118-af65f72761e7
-- title:
--   Total variation bound for brickwork outputs under the design hypothesis
-- statement:
--   This is the first part of Theorem 1.1 (equivalently Theorem 3.1) of the source.
--
--   Fix $n=2M\ge 2$ qubits on a ring, $d=2^n$, a depth $l$ and an output string $b\in\{0,1\}^n$. Let $P$ be the law of $p_U(b)=|\langle b|U|0^n\rangle|^2$ when $U\sim\mathcal C(l)$ is a depth-$l$ brickwork circuit of independent Haar $\mathrm{SU}(4)$ gates, and let $Q$ be the law of the same quantity for $U$ Haar distributed on $\mathrm{SU}(d)$. There is one absolute constant $C>0$ such that, whenever $k\ge 2$ and $\mathcal C(l)$ is an additive $d^{-k}$-approximate unitary $k$-design (diamond-norm distance of the $k$-fold twirls at most $d^{-k}$),
--
--   $$
--   d_{TV}(P,Q)\le C\sqrt{\frac{\log k}{k}} .
--   $$
--
--   The constant does not depend on $n$, $l$, $k$ or $b$. This statement is the analytic heart of the main theorem; the polynomial-depth consequences follow from it together with the design-depth theorem (Theorem 2.5).
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 1.1, p. 2, and Theorem 3.1, p. 8

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem tv_bound_design : ∃ C : ℝ, 0 < C ∧ ∀ (M l k : ℕ) (b : Bits (2 * M)), 1 ≤ M → 2 ≤ k →
    IsApproxDesign (circuitLaw M l) k (designTol M k) →
    FoundationsRL.DECLower.tvDist (outputLaw M l b) (haarOutputLaw (2 * M) b) ≤
      C * Real.sqrt (Real.log k / k) := by sorry

end BrickworkPorterThomas.Convergence
