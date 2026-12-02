-- Prove2me | Theorems.hex_1c.hex_20.Thm_DynPrincipalAgent_HJB_theorem_6_3_nonempty
-- name    : DynPrincipalAgent.HJB.theorem_6_3_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:46:40.920654+00:00
-- url     : https://prove2.me/theorems/1c205d5d-7b30-54a1-be68-79c8adbc3d97
-- title:
--   Theorem 6.3: $\mathcal A^{\infty,\theta}_{t,x}\neq\emptyset$ on $D_\theta$, with value $\ge-C_0(T-t)$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), and fix a type $\theta$. Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $(t,x)$ in the domain
--   $$D_\theta=\{(t,x):0\le t<T,\ \underline L^\theta_t<x\le\overline L^\theta_t\},$$
--   the principal's problem with unlimited quitting (6.1) has an admissible contract $(\eta,Z,\zeta)\in\mathcal A^{\infty,\theta}_{t,x}$ with $\lim_i\tau_i=T$ and $\mathcal X_{T-}=0$, whose value satisfies
--   $$J_\infty(t,x,\eta,Z,\zeta)\ \ge\ -C_0\,(T-t).$$
--   In particular the set of values defining $u_\infty(\theta;t,x)$ is nonempty.
--
--   This is the nonemptiness part of the first assertion of the main theorem (Theorem 6.3, where $u_\infty$ must be well defined on $D_\theta$). The contract is the deterministic payment $\eta^{\theta;t,x}$ of Lemma 3.4 with $Z\equiv0$, and the agent in place is always $\theta$. The agent never quits, so the quitting sequence (5.8) is $\tau_0=t$ and $\tau_i=T$ for $i\ge1$. No quitting cost is paid, and the principal's reward is $-\int_t^T\eta_s\,ds\ge-C_0(T-t)$.
--
--   **Formalization Note** The values are `valSetInf` (forward form of (6.1) with the quitting sequence `IsAssoc`). The measurability hypothesis makes the effort $I^h(\theta;s,0)\mathbf 1_{[t,\infty)}(s)$ progressively measurable on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained. It holds whenever $h$ satisfies Assumption 2.2 on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 6.3, p. 31, with u∞ from (6.1), p. 30, the quitting sequence (5.8), p. 29, and the contract of Lemma 3.4 (3.6), p. 14 (used as in the proof of Proposition 4.4, p. 27: "u1(θ; t, x) ≥ J1(θ; t, x, η^{θ;t,x}, 0) = −∫_t^T η^{θ;t,x}_s ds ≥ −C0(T − t)").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_6_3_nonempty {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (p : ℝ × ℝ) (hp : p ∈ M.D θ) :
    ∃ v ∈ M.valSetInf S θ p.1.toNNReal p.2, -M.C₀ * ((M.T : ℝ) - p.1) ≤ v := by sorry
end DynPrincipalAgent.HJB
