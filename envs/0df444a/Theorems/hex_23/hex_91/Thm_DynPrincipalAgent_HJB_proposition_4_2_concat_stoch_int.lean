-- Prove2me | Theorems.hex_23.hex_91.Thm_DynPrincipalAgent_HJB_proposition_4_2_concat_stoch_int
-- name    : DynPrincipalAgent.HJB.proposition_4_2_concat_stoch_int
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:07.382972+00:00
-- url     : https://prove2.me/theorems/2391de0f-f1f7-5922-b1d7-0df36db70ef7
-- title:
--   Concatenated contract: stochastic integral of $Z^\delta$
-- statement:
--   Let $t\le t_1\le T$ and let $Z$ be a sensitivity on $[t_1,T]$. Suppose $J^1$ is a continuous version of the stochastic integral $\int_{t_1}^{\cdot}Z\,dB$ on $[t_1,T]$ with respect to the filtration $\mathbb F^{t_1}$ of the shifted Brownian motion $B^{t_1}$; that is, $J^1$ is the Itô integral of $Z\mathbf 1_{[t_1,T]}$ for $\mathbb F^{t_1}$ and has a.s. continuous paths on $[t_1,T]$. Define the concatenated sensitivity
--   $$
--   Z^\delta_r=\begin{cases}0,& r<t_1,\\ Z_r,& r\ge t_1,\end{cases}
--   $$
--   and the process $J_s=J^1_{s\vee t_1}-J^1_{t_1}$. Then $J$ is a continuous version of $\int_t^{\cdot}Z^\delta\,dB$ on $[t,T]$ with respect to $\mathbb F^{t}$.
--
--   This is the stochastic-integral part of the admissibility of the concatenated contract $(\eta^\delta,Z^\delta)$ in Step 1 of the proof of Proposition 4.2 (ii) (and of the similar contracts (4.11), (4.15) and (4.13)). The contract pays the deterministic $\eta^0$ with $Z^\delta=0$ before $t_1$, then follows a contract started at $t_1$. The chosen version satisfies $J_{t_1}=J_t=0$ pathwise, which is the hypothesis of `proposition_4_2_concat_fwd`. For $s\ge t_1$, $J_s-J_{t_1}=J^1_s-J^1_{t_1}$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, proof of Proposition 4.2 (ii), Step 1, p. 23 (concatenated contract (η^δ, Z^δ) ∈ A^θ_{t,x}); also the concatenations (4.11), (4.13), (4.15).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_concat_stoch_int {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z J₁ : ℝ≥0 → Ω → ℝ} (hJ₁ : M.IsStochInt S t₁ Z J₁) :
    M.IsStochInt S t (fun r ω => if r < t₁ then 0 else Z r ω)
      (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by sorry
end DynPrincipalAgent.HJB
