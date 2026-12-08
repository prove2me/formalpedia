-- Prove2me | Theorems.hex_1b.hex_e7.Thm_DynPrincipalAgent_HJB_proposition_4_2_concat_fwd
-- name    : DynPrincipalAgent.HJB.proposition_4_2_concat_fwd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:29.407285+00:00
-- url     : https://prove2.me/theorems/1be7a205-f363-59c2-86b0-bd587c385405
-- title:
--   Prop 4.2 (ii) Step 1: concatenated contract has $X^{\theta;0,x,\eta^\delta,Z^\delta}=X^{\theta;\delta,x_\delta,\eta,Z}$ on $[\delta,T]$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$ and times $t\le t_1\le s\le T$. Let $\eta^0$ be a deterministic payment rate with $r\mapsto f(\theta;r,\eta^0_r)$ integrable on $[t,t_1]$. Let $(\eta,Z)$ be a contract with stochastic integral $J$ of $Z$, and concatenate:
--   $$
--   (\eta^\delta_r,Z^\delta_r)=(\eta^0_r,0)\,\mathbf 1_{[t,t_1)}(r)+(\eta_r,Z_r)\,\mathbf 1_{[t_1,T]}(r).
--   $$
--   Suppose the stochastic integral does not move on $[t,t_1]$, i.e. $J_{t_1}=J_t$ (as $Z^\delta=0$ there), and the drift of $(\eta,Z)$ is integrable on $[t_1,s]$. Then the forward utilities (2.14) agree:
--   $$
--   X^{\theta;t,x,\eta^\delta,Z^\delta}_s=X^{\theta;t_1,x_1,\eta,Z}_s,\qquad x_1=x-\int_t^{t_1}f(\theta;r,\eta^0_r)\,dr .
--   $$
--
--   This is the identity "$X^{\theta;0,x,\eta^\delta,Z^\delta}_s=X^{\theta;\delta,x_\delta,\eta,Z}_s$ for $s\in[\delta,T]$" in Step 1 of the proof of Proposition 4.2 (ii), with $t=0$, $t_1=\delta$ and $\eta^0$ the deterministic contract of `proposition_4_2_step1_path`. It uses $H(\theta;r,0)=0$.
--
--   **Formalization Note** The statement is pathwise for a fixed $\omega$; the hypothesis $J_{t_1}(\omega)=J_t(\omega)$ holds almost surely for an Itô integral of an integrand vanishing on $[t,t_1)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 1, p. 23: "(ηδ_s, Zδ_s) := (η0_s, 0)1_{[0,δ)}(s) + (η_s, Z_s)1_{[δ,T)}(s). One can easily see that X^{θ;0,x,ηδ,Zδ}_s = X^{θ;δ,xδ,η,Z}_s for s ∈ [δ,T], and τ^{θ;0,x,ηδ,Zδ} = τ^{θ;δ,xδ,η,Z}".

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_concat_fwd {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (x : ℝ)
    (η₀ : ℝ≥0 → ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hJ : J t₁ ω = J t ω) (s : ℝ≥0) (hs : t₁ ≤ s) (hsT : s ≤ M.T)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t₁ : ℝ) s)) :
    M.fwd θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
        (fun r ω => if r < t₁ then 0 else Z r ω) J s ω =
      M.fwd θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J s ω := by sorry
end DynPrincipalAgent.HJB
