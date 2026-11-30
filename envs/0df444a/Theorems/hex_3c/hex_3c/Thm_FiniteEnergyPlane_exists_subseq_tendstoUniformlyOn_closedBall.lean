-- Prove2me | Theorems.hex_3c.hex_3c.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_closedBall
-- name    : FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:04:09.908354+00:00
-- url     : https://prove2.me/theorems/3c3c55d2-83d4-5b70-b9fa-794024289834
-- title:
--   Functions on the closed disk with bounded W^{1,p} norm, p > 2, have a uniformly convergent subsequence
-- statement:
--   Let $D\subset\mathbb{C}$ be the closed unit disk and $p>2$; $L^p$ norms are taken over the open disk. If $u_n:D\to\mathbb{C}$ are $C^1$ functions with $\|u_n\|_{L^p}\le B$ and $\|Du_n\|_{L^p}\le B$ for all $n$, then some subsequence $u_{n_i}$ converges uniformly on $D$.
--
--   Role: the compactness step for sequences of approximate solutions of first-order elliptic boundary value problems on the disk.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to the open ball `ball 0 1`, and $Du$ is `fderiv ℝ u`. The subsequence is a `StrictMono` index map $\psi$, and the conclusion is `TendstoUniformlyOn (fun i => u (ψ i)) v atTop (closedBall 0 1)` for some $v:\mathbb{C}\to\mathbb{C}$.
-- source:
--   D. Gilbarg, N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Springer (2001), Theorem 7.17 and Section 7.8 (Morrey's inequality on a Lipschitz domain)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `p > 2`. A sequence of `C¹` functions `u_n` on the closed unit disk `D` with `‖u_n‖_{L^p}` and
`‖Du_n‖_{L^p}` bounded by one constant (norms on the open disk) has a subsequence converging uniformly
on `D`. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall (p : ℝ) (hp : 2 < p) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closedBall 0 1)) (B : ℝ≥0)
    (hB : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hD : ∀ n, eLpNorm (fun z => fderiv ℝ (u n) z) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ,
      TendstoUniformlyOn (fun i => u (ψ i)) v atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
