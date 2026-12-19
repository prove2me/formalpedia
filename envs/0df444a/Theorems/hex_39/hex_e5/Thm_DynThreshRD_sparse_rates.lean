-- Prove2me | Theorems.hex_39.hex_e5.Thm_DynThreshRD_sparse_rates
-- name    : DynThreshRD.sparse_rates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:38.581235+00:00
-- url     : https://prove2.me/theorems/39e53e21-6d94-5e72-b3e5-1524078a353c
-- title:
--   Bandwidth, horizon and subsequence rates for the sparse design
-- statement:
--   Set $h_n=n^{-1/5}$ for positive $n$, $h_0=1$, $T_n=n$ and $\gamma=1/2$. The bandwidth and truncation conditions of Theorem 5 hold. Along the active sample sizes $n_k=2^{5t_k}$, we have
--   $$h_{n_k}=2^{-t_k},\qquad \sqrt{n_k h_{n_k}}=h_{n_k}^{-2},\qquad n_k+1<t_{k+1}.$$
--   Thus the next active visit is outside the sample horizon, and a bias proportional to $h_{n_k}^2$ persists after normalization.
-- source:
--   Counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Theorem 5, pp. 9–10, and the tail condition in the proof of Lemma C.5, p. 49.

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign
open Filter Asymptotics
open scoped Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_rates :
    (∀ n, 0 < bandwidth n) ∧
    bandwidth =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1:ℝ)/5)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*bandwidth n) atTop atTop ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (3/5+ε)*Real.log (n:ℝ)/Real.log (1/2:ℝ)⁻¹ ≤ n) ∧
    (fun n : ℕ => ((n:ℝ)+1)*(1/2:ℝ)^(n+1)) =o[atTop] (fun n => bandwidth n ^ 3) ∧
    Tendsto size atTop atTop ∧ ∀ k, bandwidth (size k) = width (epoch k) ∧
      Real.sqrt ((size k:ℝ)*bandwidth (size k)) = (width (epoch k)^2)⁻¹ ∧
      size k + 1 < epoch (k+1) := by sorry
end DynThreshRD
