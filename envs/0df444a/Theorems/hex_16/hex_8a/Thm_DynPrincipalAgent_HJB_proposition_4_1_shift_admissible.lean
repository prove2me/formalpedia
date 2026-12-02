-- Prove2me | Theorems.hex_16.hex_8a.Thm_DynPrincipalAgent_HJB_proposition_4_1_shift_admissible
-- name    : DynPrincipalAgent.HJB.proposition_4_1_shift_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:17.448176+00:00
-- url     : https://prove2.me/theorems/168ac72e-6d91-5a28-bed6-50c2f0be80f5
-- title:
--   Proposition 4.1 (proof, (4.11)–(4.12)): the shifted contract $(\eta^n,Z)\in\mathcal A^\theta_{t,x}$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, $0\le t<T$, $x\in\mathbb R$, $\delta>0$ and $n>0$ with $t+\delta/n\le T$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x+\delta}$, with $J$ a continuous version of $\int Z\,dB$. Define the modified payment (cf. (4.11))
--   $$
--   \eta^n_s=\begin{cases} I_f\big(\theta;s,\ f(\theta;s,\eta_s)-n\big), & t\le s<t+\delta/n,\\[2pt] \eta_s, & \text{otherwise},\end{cases}
--   $$
--   where $I_f(\theta;s,\cdot)$ is the inverse of $\eta\mapsto f(\theta;s,\eta)$ on $(-\infty,C_0]$. Then:
--
--   1. $(\eta^n,Z)\in\mathcal A^\theta_{t,x}$, with the same stochastic integral $J$;
--   2. $\eta^n_s\le\eta_s$ for all $s\in[t,T]$.
--
--   On $[t,t+\delta/n)$ the drift $f(\theta;s,\eta^n_s)=f(\theta;s,\eta_s)-n$ is lowered by $n$, which absorbs the initial gap $\delta$ exactly: $\mathcal X^{\theta;t,x,\eta^n,Z}_s-\mathcal X^{\theta;t,x+\delta,\eta,Z}_s=n(s-t)-\delta$ there, and the two forward processes coincide from $t+\delta/n$ on. In particular $\mathcal X^{\theta;t,x,\eta^n,Z}_T=0$. Since the sensitivity $Z$ is unchanged, the agent's effort and $\mathbb P^{\theta,Z}$ are unchanged too, while the principal pays less. This is the key step of the monotonicity in Proposition 4.1 and Theorem 7.1 (i): $u(\theta;t,x+\delta)\le u(\theta;t,x)$.
--
--   **Formalization Note** Admissibility `InAWith` includes progressive measurability of $\eta^n$ for the filtration $\mathbb F^t$ and a uniform lower bound on $[t,T]$. The lower bound follows from $(C_0-I_f(\theta;s,y))^2\le2\Lambda_0(f(\theta;s,C_0)-y)$ and the uniform continuity of $f$ in $s$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.1, pp. 19-20, construction (4.11) and identity (4.12): "η^n_s := I_f(θ; s, f(θ; s, η_s) − n), Z^n_s := Z_s, 0 ≤ s ≤ t_n ... X^n_s − X^{θ;0,x_δ,η,Z}_s = ns − δ < 0 for s ∈ [0, t_n); and X^n_{t_n} − X^{θ;0,x_δ,η,Z}_{t_n} = 0 ... (η^n, Z^n) ∈ A^θ_{0,x}" (here in the committed form used for Theorem 7.1 (i), p. 34, without the stopping at τ_n).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_1_shift_admissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (x δ n : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hδn : (t : ℝ) + δ / n ≤ M.T)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t (x + δ) η Z J) :
    M.InAWith S θ t x (fun (r : ℝ≥0) (ω : Ω) => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω) Z J ∧
      ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, (fun (r : ℝ≥0) (ω : Ω) => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω) r ω ≤ η r ω := by sorry
end DynPrincipalAgent.HJB
