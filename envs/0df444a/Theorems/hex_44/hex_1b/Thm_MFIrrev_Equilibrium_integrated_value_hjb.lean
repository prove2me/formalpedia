-- Prove2me | Theorems.hex_44.hex_1b.Thm_MFIrrev_Equilibrium_integrated_value_hjb
-- name    : MFIrrev.Equilibrium.integrated_value_hjb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:19:56.6847+00:00
-- url     : https://prove2.me/theorems/441beee4-41cb-53d9-b2af-99b6b38a5531
-- title:
--   Integrating a solution of (4.17) gives a solution of the free-boundary problem (4.10)
-- statement:
--   This is the analytic core of the proof of Proposition 4.3: integrating a solution of the obstacle problem (4.17) in space produces a solution of the free-boundary problem (4.10).
--
--   Let $a_1,a_2>0$ and let $v(\cdot,i)$, $i=1,2$, be real functions on $(0,\infty)$ such that
--
--   1. $v(\cdot,i)\in C^1((0,\infty))$ and $v(\cdot,i)\in C^2((a_i,\infty))$;
--   2. $v$ solves the corrected (4.17): with $\bar{\mathcal L}v(y,i)=\tfrac12\sigma_i^2y^2v''(y,i)-(\delta-\sigma_i^2)yv'(y,i)+\sum_j P_{ij}v(y,j)$,
--   $$\big(\bar{\mathcal L}-(\rho+\delta)\big)v(y,i)+\eta_i-2cy\ \ge 0\ \ (0<y<a_i),\qquad =0\ \ (y>a_i),$$
--   and $v(y,i)=\kappa$ for $0<y\le a_i$;
--   3. $v(y,i)<\kappa$ if and only if $y>a_i$ (for $y>0$);
--   4. $v$ grows at most linearly: $|v(y,i)|\le C(1+y)$ for $y>0$;
--   5. $(k_1,k_2)$ solves the linear system (4.18) (with the term $(\eta_i-\delta\kappa)a_i$).
--
--   Set
--   $$w(x,i)=k_i+\int_{a_i}^x v(y,i)\,dy .$$
--   Then $w(\cdot,i)\in C^2([0,\infty))$, $|w(x,i)|\le K(1+x^2)$ on $[0,\infty)$ for some $K>0$, $\{w'(\cdot,i)<\kappa\}=\{x>a_i\}$, and $w$ solves (4.10):
--   $$(\mathcal L-\rho)w(x,i)+\eta_i x-cx^2\le0\ (0<x<a_i),\qquad =0\ (x\ge a_i),$$
--   $$w'(x,i)-\kappa=0\ (0<x\le a_i),\qquad w'(x,i)-\kappa<0\ (x>a_i),$$
--   where $\mathcal Lw(x,i)=\tfrac12\sigma_i^2x^2w''(x,i)-\delta xw'(x,i)+\sum_jP_{ij}w(x,j)$.
--
--   These are exactly the hypotheses of the verification theorem (Proposition 4.1), so combined with Proposition 4.2 this yields Proposition 4.3.
--
--   **Formalization Note** Regime index `0` is the paper's regime 1; $\eta_i$ is `eta m Q i`; $\bar{\mathcal L}$ and $\mathcal L$ are `genLbar` and `genL`. The function $v$ is arbitrary (in Proposition 4.3 it is the stopping value `vStop`); its values for $y\le 0$ play no role.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.3 (p. 28), (A.14)–(A.17), with (4.10), (4.17) and the corrected (4.18)

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem integrated_value_hjb (m : Params) (Q : Fin 2 → ℝ) (v : ℝ → Fin 2 → ℝ)
    (a k : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hv1 : ∀ j, ContDiffOn ℝ 1 (fun y => v y j) (Ioi 0))
    (hv2 : ∀ j, ContDiffOn ℝ 2 (fun y => v y j) (Ioi (a j)))
    (h417_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y ≥ 0)
    (h417_2 : ∀ j, ∀ y : ℝ, a j < y →
      genLbar m v y j - (m.ρ + m.δ) * v y j + eta m Q j - 2 * m.c * y = 0)
    (h417_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - v y j = 0)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (v y j < m.κ ↔ a j < y))
    (hgrowth : ∃ C : ℝ, ∀ j, ∀ y : ℝ, 0 < y → |v y j| ≤ C * (1 + y))
    (h418_1 : -(m.ρ + m.p 0) * k 0 + m.p 0 * k 1 + (eta m Q 0 - m.δ * m.κ) * a 0 - m.c * a 0 ^ 2
      - m.p 0 * ∫ y in (a 0)..(a 1), v y 1 = 0)
    (h418_2 : m.p 1 * k 0 - (m.ρ + m.p 1) * k 1 + (eta m Q 1 - m.δ * m.κ) * a 1 - m.c * a 1 ^ 2
      + m.p 1 * ∫ y in (a 0)..(a 1), v y 0 = 0) :
    (∀ j, ContDiffOn ℝ 2 (fun y => k j + ∫ z in (a j)..y, v z j) (Ici 0)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y →
      |k j + ∫ z in (a j)..y, v z j| ≤ K * (1 + |y| ^ 2)) ∧
    (∀ j, ∀ y : ℝ, 0 < y →
      (deriv (fun z => k j + ∫ u in (a j)..z, v u j) y < m.κ ↔ a j < y)) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m (fun z i => k i + ∫ u in (a i)..z, v u i) y j
        - m.ρ * (k j + ∫ u in (a j)..y, v u j) + eta m Q j * y - m.c * y ^ 2 ≤ 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m (fun z i => k i + ∫ u in (a i)..z, v u i) y j
        - m.ρ * (k j + ∫ u in (a j)..y, v u j) + eta m Q j * y - m.c * y ^ 2 = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y ≤ a j →
      deriv (fun z => k j + ∫ u in (a j)..z, v u j) y - m.κ = 0) ∧
    (∀ j, ∀ y : ℝ, 0 < y → a j < y →
      deriv (fun z => k j + ∫ u in (a j)..z, v u j) y - m.κ < 0) := by
  sorry
end MFIrrev.Equilibrium
