-- Prove2me | Theorems.hex_01.hex_0d.Thm_DynPrincipalAgent_HJB_shift_4_12
-- name    : DynPrincipalAgent.HJB.shift_4_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:01:41.213624+00:00
-- url     : https://prove2.me/theorems/010d4d65-efe8-5c74-a1dd-e136c016416c
-- title:
--   (4.12): lowering utility by $n$ shifts the forward process by $n(s-t)$
-- statement:
--   Let Assumption 2.2 hold. Fix a type $\theta$, times $t\le s\le T$, a level $n\ge0$, a path $\omega$, and processes $(\eta,Z)$ with $\eta_r\le C_0$ for $r\in[t,s]$ and drift $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ integrable on $[t,s]$. Define the modified payment of (4.11),
--   $$\eta^n_r:=I^f\big(\theta;r,f(\theta;r,\eta_r)-n\big).$$
--   Then:
--   1. $\eta^n_r\le\eta_r$ and $f(\theta;r,\eta^n_r)=f(\theta;r,\eta_r)-n$ for $r\in[t,s]$;
--   2. the forward processes (2.14) with the same sensitivity $Z$ (and the same version $J$ of $\int Z\,dB$) satisfy
--   $$\mathcal X^{\theta;t,x',\eta^n,Z}_s-\mathcal X^{\theta;t,x,\eta,Z}_s=(x'-x)+n\,(s-t).$$
--
--   With $t=0$, $x'=x$ and starting point $x_\delta=x+\delta$ for $\eta$, this is the identity (4.12),
--   $$\mathcal X^n_s-\mathcal X^{\theta;0,x_\delta,\eta,Z}_s=ns-\delta ,$$
--   used in the proof of the monotonicity Proposition 4.1. Lowering the agent's utility rate by $n$ on the short interval $[0,\delta/n]$ exactly absorbs the extra promised utility $\delta$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.1, proof of Proposition 4.1, construction (4.11) and identity (4.12), pp. 19–20.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem shift_4_12 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) {Ω : Type} (θ : Θ) (t : ℝ≥0)
    (x x' n : ℝ) (hn : 0 ≤ n) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s)
    (hsT : s ≤ M.T) (hη : ∀ r : ℝ, r ∈ Icc (t : ℝ) s → η r.toNNReal ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s)) :
    (∀ r : ℝ, r ∈ Icc (t : ℝ) s →
      M.If θ r (M.f θ r (η r.toNNReal ω) - n) ≤ η r.toNNReal ω ∧
      M.f θ r (M.If θ r (M.f θ r (η r.toNNReal ω) - n)) = M.f θ r (η r.toNNReal ω) - n) ∧
    M.fwd θ t x' (fun r ω' => M.If θ r (M.f θ r (η r ω') - n)) Z J s ω
      - M.fwd θ t x η Z J s ω = (x' - x) + n * ((s : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
