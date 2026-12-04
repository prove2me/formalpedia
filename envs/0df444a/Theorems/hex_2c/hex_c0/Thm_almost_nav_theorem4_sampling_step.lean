-- Prove2me | Theorems.hex_2c.hex_c0.Thm_almost_nav_theorem4_sampling_step
-- name    : almost_nav_theorem4_sampling_step
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.205327+00:00
-- url     : https://prove2.me/theorems/2cc0fed4-c030-545b-970a-72cfc72c0d85
-- title:
--   Theorem 4: sampling estimate of ownership size
-- statement:
--   Let $P$ be a set of $n$ points, $U \subseteq P$, $\gamma\in[0,1)$ and $\delta\in(0,1)$ with $|U| > (1-\gamma)n$. Draw $w$ points $x_1,\dots,x_w$ independently and uniformly from $P$, where
--
--   $$w \ \ge\ \frac{16\,\log(n/\delta)}{1-\gamma}.$$
--
--   Then
--
--   $$\Pr\Bigl[\,\bigl|\{ i : x_i \in U \}\bigr| \le \tfrac{(1-\gamma)w}{2}\Bigr] \;\le\; \frac{\delta}{n}.$$
--
--   This is the concentration step in the near-linear-time construction of $\gamma$-almost navigable graphs: a sample of $O(\log(n/\delta)/(1-\gamma))$ points reliably detects points that own too many others.
--
--   **Formalization Note** The probability is stated by counting: at most $(\delta/n)\cdot n^w$ of the $n^w$ sample tuples in $P^w$ are bad.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 2.2, proof of Theorem 4 (Chernoff step)

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_theorem4_sampling_step {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (γ δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hU : (1 - γ) * (Fintype.card V : ℝ) < U.card) (w : ℕ)
    (hw : 16 * Real.log ((Fintype.card V : ℝ) / δ) / (1 - γ) ≤ (w : ℝ)) :
    (((Finset.univ : Finset (Fin w → V)).filter fun f =>
        ((Finset.univ.filter fun i => f i ∈ U).card : ℝ) ≤ (1 - γ) * w / 2).card : ℝ)
      ≤ δ / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ w := by
  sorry
