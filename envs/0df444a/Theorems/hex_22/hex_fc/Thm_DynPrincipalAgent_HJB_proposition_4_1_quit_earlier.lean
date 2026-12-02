-- Prove2me | Theorems.hex_22.hex_fc.Thm_DynPrincipalAgent_HJB_proposition_4_1_quit_earlier
-- name    : DynPrincipalAgent.HJB.proposition_4_1_quit_earlier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:18:39.202218+00:00
-- url     : https://prove2.me/theorems/22fc7c1f-ad44-5f29-9a7c-47703b0c1fbd
-- title:
--   Prop. 4.1 (proof): the shifted contract quits earlier, $\tau^{\theta;t,x,\eta^n,Z}\le\tau^{\theta;t,x+\delta,\eta,Z}$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$, a starting time $t$, a level $x$, a shift $\delta\ge0$ and $n\ge0$. Let $(\eta,Z)$ be controls with $\eta_r\le C_0$ on $[t,T]$, let $J$ play the role of $\int Z\,dB$, and fix a path $\omega$ on which the drift $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ is integrable on $[t,T]$. As in (4.11), lower the payment on the initial window $[t,t+\delta/n)$:
--   $$
--   \eta^n_r:=\begin{cases} I^f\big(\theta;r,f(\theta;r,\eta_r)-n\big), & r<t+\delta/n,\\ \eta_r, & r\ge t+\delta/n,\end{cases}
--   $$
--   so that $f(\theta;r,\eta^n_r)=f(\theta;r,\eta_r)-n$ on the window. Let
--   $$
--   \tau^{\theta;t,y,\eta,Z}=\inf\{s\in[t,T]:\mathcal X^{\theta;t,y,\eta,Z}_s\le\underline L^\theta_s\}\wedge T
--   $$
--   be the agent's quitting time (3.9) for the forward utility (2.14) started from $y$. Then
--   $$
--   \tau^{\theta;t,x,\eta^n,Z}\ \le\ \tau^{\theta;t,x+\delta,\eta,Z}.
--   $$
--
--   This is the comparison $\tau^{\theta;0,x,\eta^n,Z^n}\le\tau^\delta$ used in the proof of Proposition 4.1 (monotonicity of $u_1$). By (4.12) the modified forward utility started at $x$ stays below the original one started at $x+\delta$ on all of $[t,T]$: the two differ by $n(s-t)-\delta\le0$ on the window and coincide afterwards. Hence the modified agent reaches the lower barrier no later.
--
--   **Formalization Note** The quitting time is `Model.hitTime`, Mathlib's `hittingBtwn` of the set $(-\infty,0]$ by $\mathcal X_s-\underline L^\theta_s$ on $[t,T]$. The statement is pathwise, for a fixed $\omega$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.1, pp. 19-20, (4.11)-(4.12): "X^n_s − X^{θ;0,xδ,η,Z}_s = ns − δ < 0 for s ∈ [0, tn); and X^n_{tn} − X^{θ;0,xδ,η,Z}_{tn} = 0 ... Moreover, note that (4.12) implies that τ^{θ;0,x,ηn,Zn} = τn 1{τn<tn} + τδ 1{τn=tn} ≤ τδ"; quitting time (3.9), p. 15.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_1_quit_earlier {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (θ : Θ) {Ω : Type} (t : ℝ≥0) (x δ n : ℝ) (hn : 0 ≤ n)
    (hδ : 0 ≤ δ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) :
    M.hitTime θ t x (fun r ω' =>
      if (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω') - n) else η r ω') Z J ω ≤
      M.hitTime θ t (x + δ) η Z J ω := by sorry
end DynPrincipalAgent.HJB
