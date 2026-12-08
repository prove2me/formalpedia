-- Prove2me | Theorems.hex_2a.hex_9b.Thm_MindUpload_OpenRI_exactStepUpCountFromIntervals
-- name    : MindUpload.OpenRI.exactStepUpCountFromIntervals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T02:44:35.689799+00:00
-- url     : https://prove2.me/theorems/2a9be9ad-0463-52bd-8d79-46e69fa78799
-- title:
--   A finite certificate for an exact step-up rejection count from reported p-value intervals
-- statement:
--   Let $S$ index a finite family of tests. For each $i\in S$, the unknown exact p-value $x_i$ is constrained to a nonempty closed interval $[l_i,u_i]$. Each p-value can be chosen independently within its interval, in the sense of feasibility, not probabilistic independence. For a given sequence of critical values $\tau_j$, define the step-up rejection count to be the largest positive $j$ with at least $j$ entries $x_i\le \tau_j$, or zero if there is no such $j$. This includes the [Benjamini–Hochberg](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x) choice $\tau_j=\alpha j/|S|$ for a nonempty family.
--
--   For a specified integer $k\ge0$, prove that an admissible p-value vector with exactly $k$ rejections exists if and only if there is a subset $T\subseteq S$ of size $k$ with $l_i\le\tau_k$ for all $i\in T$, such that the vector
--   $$y_i=\begin{cases}\min(u_i,\tau_k),&i\in T,\\u_i,&i\notin T\end{cases}$$
--   has fewer than $j$ entries at or below $\tau_j$ for every $j>k$. For $k=0$ the subset is empty; the criterion uses just the upper endpoints.
--
--   The check for an exact count matters: the possible counts need not fill a whole integer interval. For example, with two tests, $\alpha=1/2$, $x_1\in[1/3,2/3]$ and $x_2=1/2$, the attainable counts are zero and two, not one.
--
--   The question extends OpenRI's public printed-precision example to auditing an exact decision count under a step-up rule. The result is conditional on closed input intervals and does not establish a false-discovery-rate guarantee. When rounding cells have open endpoints, using their closures provides a relaxation rather than the exact original audit.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace MindUpload.OpenRI

open Classical in
noncomputable def stepPass {I : Type*} (S : Finset I) (tau : ℕ → ℝ)
    (x : I → ℝ) (j : ℕ) : Prop :=
  0 < j ∧ j ≤ (S.filter (fun i => x i ≤ tau j)).card

open Classical in
noncomputable def upperWitness {I : Type*}
    (T : Finset I) (u : I → ℝ) (t : ℝ) : I → ℝ :=
  fun i => if i ∈ T then min (u i) t else u i

theorem exactStepUpCountFromIntervals {I : Type*}
    (S : Finset I) (tau : ℕ → ℝ) (l u : I → ℝ) (k : ℕ)
    (hlu : ∀ i ∈ S, l i ≤ u i) :
    (∃ x : I → ℝ, (∀ i ∈ S, l i ≤ x i ∧ x i ≤ u i) ∧
      (k = 0 ∨ stepPass S tau x k) ∧ (∀ j, k < j → ¬ stepPass S tau x j)) ↔
    (∃ T : Finset I, T ⊆ S ∧ T.card = k ∧ (∀ i ∈ T, l i ≤ tau k) ∧
      (∀ j, k < j → ¬ stepPass S tau (upperWitness T u (tau k)) j)) := by sorry

end MindUpload.OpenRI
