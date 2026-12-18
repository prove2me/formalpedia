-- Prove2me | Theorems.hex_02.hex_ef.Thm_QBehNSA_corollary_S14
-- name    : QBehNSA.corollary_S14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:47.562734+00:00
-- url     : https://prove2.me/theorems/02ef97c0-c8d2-54c5-ba68-2aad5930de28
-- title:
--   Corollary S14 — dimension bounds $q_m\le D^{\mathrm{sr}}_m\le m$, $q_m\le D_m\le24m$, both $\Theta((2-\alpha_m)^{-1})$, at a classical limit
-- statement:
--   Let $m\ge3$, $\alpha_m=2-2/m$ and $q_m=m/\gcd(m,2)$.
--
--   1. Every finite-dimensional realization of $p_{\alpha_m}$ has local dimensions $d_A\ge q_m$, $d_B\ge q_m$.
--   2. The same lower bounds hold for the quantum dimensions allowed to each party when arbitrary shared classical randomness is free.
--   3. $p_{\alpha_m}$ has a realization with both local dimensions $24m$, and one with free shared randomness and local dimensions $m$; if $D_m$ is the least $D$ permitting a realization with both local dimensions at most $D$ and $D^{\mathrm{sr}}_m$ the corresponding quantity with free shared randomness, then $q_m\le D^{\mathrm{sr}}_m\le m$ and $q_m\le D_m\le24m$ (S18).
--   4. Both quantities are $\Theta((2-\alpha_m)^{-1})$: $(2-\alpha_m)^{-1}\le q_m\le D^{\mathrm{sr}}_m\le2(2-\alpha_m)^{-1}$ and $(2-\alpha_m)^{-1}\le D_m\le48(2-\alpha_m)^{-1}$,
--   5. although $p_{\alpha_m}\to p_2$ and $p_2$ is classical local.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - reading: both quantities are $\Theta((2-\alpha_m)^{-1})$ → the explicit bounds $(2-\alpha_m)^{-1}\le q_m\le D^{\mathrm{sr}}_m\le2(2-\alpha_m)^{-1}$ and $(2-\alpha_m)^{-1}\le D_m\le48(2-\alpha_m)^{-1}$; reason: the proof (p. 13) derives the $\Theta$ claim from $m/2\le q_m\le m$ and $m=2/(2-\alpha_m)$ together with (S18), which give exactly these constants
--   - reading: arbitrary shared classical randomness, $r=\int r_\lambda\,d\mu(\lambda)$ → a probability measure $\mu$ on a measurable space $\Omega$ (`Type`) and a measurable family $r_\omega$ of behaviors, each realizable with local dimensions $(d_A,d_B)$, with $p=\int r_\omega\,d\mu$ coordinatewise; reason: the proof's model on p. 13; measurability is needed for the integral; a branch realizable in smaller dimensions is realizable in $(d_A,d_B)$ by padding
--   - encoding: $D_m$, $D^{\mathrm{sr}}_m$ the least such $D$ → `sInf` over $\mathbb N$ of the set of admissible $D$, with realizations in dimensions $24m$ and $m$ stated as clauses; reason: the stated realizations make the sets nonempty, so the infimum is the least element
--   - encoding: $p_{\alpha_m}\to p_2$ along $m\ge3$ → $p_{2-2/n}\to p_2$ as $n\to\infty$ over $n\in\mathbb N$; reason: finitely many initial terms do not affect the limit
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S14, p. 12, Eq. (S18)

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_02.hex_2c.Def_QBehNSA_Dimension

open Filter Topology

namespace QBehNSA

/-- **Corollary S14 (Exact dimension growth at a classical limit).** arXiv:2609.18865v1,
Corollary S14, p. 12, Eq. (S18). Let `m ≥ 3`, `α_m = 2 − 2/m`, `q_m = m / gcd(m, 2)`.
(a) every finite-dimensional realization of `p_{α_m}` has `d_A ≥ q_m`, `d_B ≥ q_m`;
(b) the same with arbitrary free shared classical randomness;
(c) `D_m` and `D^sr_m` (least `D` permitting a realization, resp. with shared randomness, with
both local dimensions `≤ D`) satisfy `q_m ≤ D^sr_m ≤ m` and `q_m ≤ D_m ≤ 24m`, realizations in
dimensions `24m` and (with shared randomness) `m` existing;
(d) both are `Θ((2 − α_m)⁻¹)`, with the constants of the proof:
`(2 − α_m)⁻¹ ≤ q_m ≤ D^sr_m ≤ 2(2 − α_m)⁻¹` and `(2 − α_m)⁻¹ ≤ D_m ≤ 48(2 − α_m)⁻¹`;
(e) although `p_{α_m} → p₂` and `p₂` is classical local. -/
theorem corollary_S14 (m : ℕ) (hm : 3 ≤ m) :
    let α : ℝ := 2 - 2 / (m : ℝ)
    let q : ℕ := m / Nat.gcd m 2
    (∀ dA dB : ℕ, IsQRealization (curve α) dA dB → q ≤ dA ∧ q ≤ dB) ∧
      (∀ dA dB : ℕ, IsQRealizationSR (curve α) dA dB → q ≤ dA ∧ q ≤ dB) ∧
      IsQRealization (curve α) (24 * m) (24 * m) ∧ IsQRealizationSR (curve α) m m ∧
      q ≤ minDimSR (curve α) ∧ minDimSR (curve α) ≤ m ∧
      q ≤ minDim (curve α) ∧ minDim (curve α) ≤ 24 * m ∧
      (2 - α)⁻¹ ≤ (q : ℝ) ∧ (q : ℝ) ≤ (minDimSR (curve α) : ℝ) ∧
      (minDimSR (curve α) : ℝ) ≤ 2 * (2 - α)⁻¹ ∧
      (2 - α)⁻¹ ≤ (minDim (curve α) : ℝ) ∧ (minDim (curve α) : ℝ) ≤ 48 * (2 - α)⁻¹ ∧
      Tendsto (fun n : ℕ => curve (2 - 2 / (n : ℝ))) atTop (𝓝 (curve 2)) ∧
      curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by sorry

end QBehNSA
