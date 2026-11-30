-- Prove2me | Theorems.hex_08.hex_82.Thm_MulticolourRamsey_theorem_1_1
-- name    : MulticolourRamsey.theorem_1_1
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T21:02:10.104989+00:00
-- url     : https://prove2.me/theorems/0882b1ff-9ee7-557e-9505-34ac22ad9afe
-- title:
--   Theorem 1.1 — $R_r(k) \le e^{-\delta k} r^{rk}$ (eventual, $\exists\delta>0$)
-- statement:
--   For every integer $r \ge 2$ there exists a constant $\delta = \delta(r) > 0$ such that the $r$-colour diagonal Ramsey number satisfies
--
--   $$R_r(k) \le e^{-\delta k}\, r^{rk}$$
--
--   for all sufficiently large $k$. Here $R_r(k)$ is the least $n$ such that every $r$-colouring of the edges of $K_n$ contains a monochromatic $K_k$. This is the first exponential improvement over the Erdős–Szekeres bound $R_r(k) \le r^{rk}$ for $r \ge 3$, and gives a shorter proof of the two-colour theorem of Campos–Griffiths–Morris–Sahasrabudhe.
--
--   **Formalization Note.** $R_r(k)$ is `AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun _ => k)`; 'for all sufficiently large $k$' is `∀ᶠ k in atTop`.
-- source:
--   Balister–Bollobás–Campos–Griffiths–Hurley–Morris–Sahasrabudhe–Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197 (2024), https://arxiv.org/abs/2410.17197, Theorem 1.1

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open Filter Finset
open scoped BigOperators

namespace MulticolourRamsey
theorem theorem_1_1 (r : ℕ) (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
        Real.exp (-δ * (k : ℝ)) * (r : ℝ) ^ (r * k) := by sorry
end MulticolourRamsey
