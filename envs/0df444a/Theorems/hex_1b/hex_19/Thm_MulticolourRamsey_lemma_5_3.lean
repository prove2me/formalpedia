-- Prove2me | Theorems.hex_1b.hex_19.Thm_MulticolourRamsey_lemma_5_3
-- name    : MulticolourRamsey.lemma_5_3
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:51:25.084613+00:00
-- url     : https://prove2.me/theorems/1b19d1f2-7019-5b7c-b52e-350990222283
-- title:
--   Lemma 5.3 — off-diagonal Erdős–Szekeres estimate
-- statement:
--   Let $k, r \ge 2$, $\varepsilon \in (0,1)$, and $s_1,\dots,s_r \le k$ with $s = \sum_i s_i \ge \varepsilon^2 k$. Then
--
--   $$R_r(k-s_1,\dots,k-s_r) \le e^{-\varepsilon^3 k/2}\Big(\frac{1+\varepsilon}{r}\Big)^{s} r^{rk}.$$
--
--   This off-diagonal estimate, a consequence of the Erdős–Szekeres bound, is used to handle the case where the regularity decomposition already forces a large monochromatic book.
--
--   **Formalization Note.** the target sizes are `fun i => k - s i`.
-- source:
--   Balister–Bollobás–Campos–Griffiths–Hurley–Morris–Sahasrabudhe–Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197 (2024), https://arxiv.org/abs/2410.17197, Lemma 5.3

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open Filter Finset
open scoped BigOperators

namespace MulticolourRamsey
theorem lemma_5_3 (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (s : Fin r → ℕ) (hs : ∀ i, s i ≤ k) (hsum : ε ^ 2 * (k : ℝ) ≤ ∑ i, (s i : ℝ)) :
    (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun i => k - s i) : ℝ) ≤
      Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * ((1 + ε) / (r : ℝ)) ^ (∑ i, s i) * (r : ℝ) ^ (r * k) := by sorry
end MulticolourRamsey
