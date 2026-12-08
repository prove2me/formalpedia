-- Prove2me | Theorems.hex_45.hex_f7.Thm_MFIrrev_Equilibrium_vStop_concave
-- name    : MFIrrev.Equilibrium.vStop_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:23.357968+00:00
-- url     : https://prove2.me/theorems/45f75ede-f49e-5a48-b6f4-4a1cc2988fcd
-- title:
--   The stopping value $v(\cdot,j)$ is concave
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j,\varphi_j,\zeta_j>0$, $p_j\in(0,1)$, $\alpha\in(0,1)$, $\varphi_j>\rho+\delta$ and Assumption 2.1, $\rho>2\max\{\sigma_1^2,\sigma_2^2\}$. For capacities $Q_j>0$ write $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$, and let $v$ be the value function of the optimal stopping problem (4.13),
--
--   $$v(x,i)=\inf_{\tau}\bar E_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big],$$
--
--   where the infimum runs over all $\mathbb F$-stopping times with values in $[0,\infty]$ and $\bar X_t=x\exp\big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_s}ds+\int_0^t\sigma_{\varepsilon_s}dB_s\big)$ is the process (4.14). Then for each regime $j$ the map
--
--   $$x\longmapsto v(x,j)\quad\text{is concave on }[0,\infty).$$
--
--   Because $\bar X$ is linear in its initial value, the payoff of every fixed stopping time is an affine function of $x$, and $v(\cdot,j)$ is an infimum of such functions. Concavity is the structural property behind the threshold form of the stopping region in Proposition 4.2(i), and it gives the sign $v''\le0$ in the continuation region used to establish the obstacle inequality of (4.17).
--
--   **Formalization Note** The value function is the platform definition `vStop`, an infimum over stopping times of the expected payoff under $P_{(x,i)}$ = `Pcond P S i`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.1.2, optimal stopping problem (4.13)–(4.15), p. 15, and Appendix A, proof of Proposition 4.2, p. 27; the payoff of (4.13) is affine in the initial value x since X̄ in (4.14) is linear in x

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_concave (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ConcaveOn ℝ (Ici 0) (fun y => vStop m P S Q y j) := by sorry
end MFIrrev.Equilibrium
