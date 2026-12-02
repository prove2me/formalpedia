-- Prove2me | Theorems.hex_00.hex_28.Thm_MFIrrev_Equilibrium_thresholds_continuous
-- name    : MFIrrev.Equilibrium.thresholds_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:08:23.56586+00:00
-- url     : https://prove2.me/theorems/0028ea8a-7772-551e-92f2-ab603f98033f
-- title:
--   Continuity of the free boundaries $Q\mapsto a(Q)$
-- statement:
--   Assume the standing assumptions ($\delta>0$, $\sigma_j>0$, $0<p_j<1$), Assumption 2.1 ($\rho,c,\kappa,\zeta_j>0$, $0<\alpha<1$, $\varphi_j>\rho+\delta$, $2\max_j\sigma_j^2<\rho$) and $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$.
--
--   Let $Q\mapsto A(Q)=(A_1(Q),A_2(Q))$ be any map which assigns to each $Q\in(0,\infty)^2$ nonnegative free boundaries of the stopping problem (4.13), i.e.
--
--   $$A_j(Q)\ge0,\qquad v^Q(y,j)<\kappa\iff y>A_j(Q)\qquad(y>0,\ j=1,2).$$
--
--   Then $A$ is continuous on $(0,\infty)^2$: if $Q^n\to Q$ in $(0,\infty)^2$ then $A(Q^n)\to A(Q)$.
--
--   This is the second half of Step 1 of the proof of Theorem 4.1, where it is derived from the implicit function theorem applied to the system (4.23) characterizing the free boundaries. Together with the continuity of the stationary means in the barriers it gives the continuity of the fixed-point map $Q\mapsto\mathcal RQ$ (Step 2).
--
--   **Formalization Note** Nonnegative boundaries are uniquely determined by the displayed equivalence, so the statement does not depend on the choice of $A$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, proof of Theorem 4.1, Existence, Step 1 (p. 23): continuity of Q ↦ a_i(Q) via the implicit function theorem for (4.23)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem thresholds_continuous (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (A : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hA : ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → (∀ j, 0 ≤ A Q j) ∧
      ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ A Q j < y)) :
    ContinuousOn A {Q | ∀ j, 0 < Q j} := by sorry
end MFIrrev.Equilibrium
