-- Prove2me | Theorems.hex_13.hex_9a.Thm_PriorAgnosticAgg_binRegret_linear_pool_le
-- name    : PriorAgnosticAgg.binRegret_linear_pool_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:20.028696+00:00
-- url     : https://prove2.me/theorems/139a7f13-0487-5336-8cb5-4cb624920d74
-- title:
--   Linear pools: $L(wx_1+(1-w)x_2)\le\max(w,1-w)^2(\theta_2-\theta_1)^2/4$
-- statement:
--   **Linear opinion pools on binary-signal structures.** In the setting of the proof of Theorem 3.2 (state space $\{\theta_1,\theta_2\}$, any prior $\lambda$, two conditionally independent binary-signal experts), let $w\in[0,1]$. The linear pool $f_w(x_1,x_2)=wx_1+(1-w)x_2$ satisfies
--   $$L(f_w)\ \le\ \frac{\max(w,1-w)^2\,(\theta_2-\theta_1)^2}{4}.$$
--
--   For $w=\tfrac12$ this is the simple-averaging bound $\tfrac1{16}$ of Tables 2 and 4. For $w\in\{0,1\}$ it is the bound $\tfrac14$ for following one expert. The bound is sharp: under a uniform prior, give the larger weight to an uninformed expert and let the other expert be perfectly informed. Among all linear pools, simple averaging is therefore the unique minimax choice.
-- source:
--   arXiv:2604.24517v2, Section 3.3 and Tables 2/4 (Simple Averaging baseline); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π)); linear opinion pools (Section 1, 'linear pooling')

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_linear_pool_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ w : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      ≤ max w (1 - w) ^ 2 * (θ₂ - θ₁) ^ 2 / 4 := by sorry
end PriorAgnosticAgg
