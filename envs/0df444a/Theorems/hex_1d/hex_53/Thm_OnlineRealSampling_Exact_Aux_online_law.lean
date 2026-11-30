-- Prove2me | Theorems.hex_1d.hex_53.Thm_OnlineRealSampling_Exact_Aux_online_law
-- name    : OnlineRealSampling.Exact.Aux.online_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:55.341079+00:00
-- url     : https://prove2.me/theorems/1d53ba3c-e7a4-5337-9d94-839d4d26fa72
-- title:
--   Law of Algorithm 2 after n iterations
-- statement:
--   Fix an adaptive rule assigning a valid CDF oracle $F_i$ to each history $[X_1,\dots,X_{i-1}]$, and run Algorithm 2 with parameter $\epsilon$ on fair bits. For every $n$ the first $n$ iterations halt almost surely, and there are weights $c_n(xs,m)\ge0$, vanishing unless $xs$ has length $n$ and $1\le m\le\Delta_{n+1}$, with
--
--   $$\sum_m c_n(xs,m)=\prod_{i=1}^{n}f_i(x_i)$$
--
--   for every history $xs=[x_1,\dots,x_n]$, such that for every family $G(xs,\mathrm{ps},\cdot)$ of measurable functions of a bit sequence,
--
--   $$\mathbb E\big[G(X_{1:n},\ \mathrm{state}_n,\ \text{unread bits})\big]=\sum_{xs}\sum_m c_n(xs,m)\,\mathbb E\big[G(xs,(t_n,\Delta_n,Z,m),B')\big],$$
--
--   where on the right $Z$ is uniform on $\{0,\dots,m-1\}$ and $B'$ is an independent fair bit sequence. This is the induction behind Proposition 6.1: conditionally on the history, the recycled state is uniform and the remaining bits are fresh.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 6, proof of Proposition 6.1, pp. 13–14

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- The law of Algorithm 2 after `n` iterations (fixed adaptive target rule `orc`): the run halts
almost surely, and the joint law of the output history, the persistent state and the unread fair
bits is a mixture over `(xs, M)` of `Z ∼ Unif{0,…,M-1}` independent of fair bits, with weights
summing over `M` to `∏ f_i(x_i)`. -/
theorem online_law (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid) (n : ℕ) :
    ∃ c : List ℕ → ℕ → ℝ≥0∞,
      coinMeasure {ω | onlineRun w ε (fun h => (orc h).toOracleAccess) ω n = none} = 0 ∧
      (∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched ε (n + 1)) ∧
      (∀ xs : List ℕ, xs.length = n → ∑' m, c xs m =
          ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (orc (xs.take i)).F (xs.getD i 0))) ∧
      (∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, (match onlineRun w ε (fun h => (orc h).toOracleAccess) ω n with
            | none => 0
            | some st => G (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))) ∂coinMeasure =
          ∑' xs, ∑' m, c xs m *
            ∫⁻ p, G xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2 ∂(stepMeasure m)) := by sorry
end OnlineRealSampling.Exact.Aux
