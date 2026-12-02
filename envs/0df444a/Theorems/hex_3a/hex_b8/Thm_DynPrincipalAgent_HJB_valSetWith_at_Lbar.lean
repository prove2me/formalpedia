-- Prove2me | Theorems.hex_3a.hex_b8.Thm_DynPrincipalAgent_HJB_valSetWith_at_Lbar
-- name    : DynPrincipalAgent.HJB.valSetWith_at_Lbar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:18:01.488605+00:00
-- url     : https://prove2.me/theorems/3ab85a58-85a9-5823-a68e-9518c0cee739
-- title:
--   Principal's reward at the upper barrier equals $-C_0(T-t)$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, a time $t<T$ and any function $g:\mathbb R\to\mathbb R$ (the value of a new hire after a quitting). For $(\eta,Z)\in\mathcal A^\theta_{t,x}$ let
--   $$\tau=\tau^{\theta;t,x,\eta,Z}=\inf\{s\ge t:\mathcal X^{\theta;t,x,\eta,Z}_s\le\underline L^\theta_s\}\wedge T$$
--   be the agent's quitting time (3.9), and consider the principal's reward
--   $$J_g(\theta;t,x,\eta,Z)=\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big].$$
--   With $g=\bar u_0$ this is $J_1$ of (3.9), whose supremum is $u_1$; with $g=\bar u_{n-1}$ it is the objective of (5.1), whose supremum is $u_n$.
--
--   At the upper barrier $x=\overline L^\theta_t$, every value of this reward equals the boundary value:
--   $$J_g(\theta;t,\overline L^\theta_t,\eta,Z)=-C_0\,(T-t)\qquad\text{for all }(\eta,Z)\in\mathcal A^\theta_{t,\overline L^\theta_t}.$$
--
--   This is the content of the boundary condition $u_1(\theta;t,\overline L^\theta_t)=-C_0(T-t)$ in (4.4) of Proposition 4.4 (and of its analogue for $u_n$). At the upper barrier the contract must be $(C_0,0)$, the agent never quits, and the principal pays $C_0$ per unit time while receiving no effort.
--
--   **Formalization Note** The value set `valSetWith` records $J_g$ for each admissible $(\eta,Z)$, a continuous version $J$ of $\int Z\,dB$ and a version $I$ of the Itô integral of the induced effort defining $\mathbb P^{\theta,Z}$. The theorem says every recorded value equals $-C_0(T-t)$, i.e. the value set is contained in $\{-C_0(T-t)\}$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.4, eq. (4.4) (first boundary condition), p. 18, with its proof on p. 25 ("Since A^θ_{t,L̄^θ_t} = {(C0, 0)}, the equality u1(θ; t, L̄^θ_t) = −C0(T − t) is obvious"); J1 from (3.9), p. 15, and (5.1), p. 26.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem valSetWith_at_Lbar {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type}
    [MeasurableSpace Ω] (S : Setting Ω) (g : ℝ → ℝ) (t : ℝ≥0) (ht : t < M.T) (v : ℝ)
    (hv : v ∈ M.valSetWith S g θ t (M.Lbar θ t)) :
    v = -M.C₀ * ((M.T : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
