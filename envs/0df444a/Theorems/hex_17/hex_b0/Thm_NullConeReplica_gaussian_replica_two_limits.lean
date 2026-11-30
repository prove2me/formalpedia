-- Prove2me | Theorems.hex_17.hex_b0.Thm_NullConeReplica_gaussian_replica_two_limits
-- name    : NullConeReplica.gaussian_replica_two_limits
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:02:39.88176+00:00
-- url     : https://prove2.me/theorems/17b016af-9a4d-40a3-b1b9-3dc62cbb4836
-- title:
--   All-orders fixed-cutoff agreement with divergent Gaussian replica mass
-- statement:
--   Set $L(u)=e^{-u}$ and $g(u)=e^{-u-u^2/2}$. In the two-area model with one leading weight $L(u)$ and $N$ repeated weights $L(u)g(u)$, put
--
--   $$
--   Z_N(u)=L(u)+NL(u)g(u),\qquad T_N(u)=L(u)^2+N(L(u)g(u))^2.
--   $$
--
--   For every fixed $N$ and every nonnegative integer $j$, multiplying each of the three discrepancies
--
--   $$
--   Z_N/L-1,\qquad T_N/L^2-1,\qquad 1-T_N/Z_N^2
--   $$
--
--   by $u^j$ gives a limit of zero as $u\to\infty$. For every fixed $u>0$, the cutoff limit instead satisfies $Z_N(u)\to\infty$ and $T_N(u)/Z_N(u)^2\to0$ as $N\to\infty$.
--
--   The explicit model shows why agreement of the moments at each fixed cutoff requires a uniform estimate to control the cutoff limit.
-- source:
--   Original Prove2Me two-area replica model motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eq. (D.47), https://arxiv.org/html/2611.34924v1#A4.E47.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem NullConeReplica.gaussian_replica_two_limits :
    let leading : ℝ → ℝ := fun u => Real.exp (-u)
    let gap : ℝ → ℝ := fun u => Real.exp (-u - u^2/2)
    let one : ℕ → ℝ → ℝ := fun N u => leading u + N * (leading u * gap u)
    let two : ℕ → ℝ → ℝ := fun N u => (leading u)^2 + N * (leading u * gap u)^2
    (∀ N j : ℕ,
      Tendsto (fun u => u^j * (one N u / leading u - 1)) atTop (𝓝 0) ∧
      Tendsto (fun u => u^j * (two N u / (leading u)^2 - 1)) atTop (𝓝 0) ∧
      Tendsto (fun u => u^j * (1 - two N u / (one N u)^2)) atTop (𝓝 0)) ∧
    (∀ u : ℝ, 0 < u →
      Tendsto (fun N => one N u) atTop atTop ∧
      Tendsto (fun N => two N u / (one N u)^2) atTop (𝓝 0)) := by sorry
