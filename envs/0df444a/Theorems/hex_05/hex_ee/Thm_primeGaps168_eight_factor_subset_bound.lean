-- Prove2me | Theorems.hex_05.hex_ee.Thm_primeGaps168_eight_factor_subset_bound
-- name    : primeGaps168_eight_factor_subset_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:48:24.957085+00:00
-- url     : https://prove2.me/theorems/05eed487-7275-5270-ba0c-945cd9ae0cad
-- title:
--   An eight-factor subset bound for row 17 of PrimeGaps168
-- statement:
--   Let $S=\{0,1,\ldots,7\}$. A real weight $f(D)$ on each subset of $S$ obeys the following interval bounds, listed in order for sizes $0,1,2,3,4$:
--   $$[0,1],\quad[-1.02,0],\quad[0.5,1.04],\quad[-1.06,-0.75],\quad[0.548,1.07].$$
--   Five-element subsets omitting $7$ have weights in $[-1.415,0]$. Every other subset has weight zero. Prove that
--   $$\left|\sum_{D\subseteq S} f(D)\right|\le65.$$
--   This bounds the signed weight in the eight-factor integral of row 17 when the largest coordinate is indexed by $7$.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=17, j=6, N=8). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib
open Finset

theorem primeGaps168_eight_factor_subset_bound (f : Finset (Fin 8) → ℝ)
    (bounds : ∀ D,
      (if D.card = 1 then -1.02 else if D.card = 2 then 0.5 else
        if D.card = 3 then -1.06 else if D.card = 4 then 0.548 else 0) -
        (if D.card = 5 ∧ 7 ∉ D then 1.415 else 0) ≤ f D ∧
      f D ≤ (if D.card = 0 then 1 else if D.card = 2 then 1.04 else
        if D.card = 3 then -0.75 else if D.card = 4 then 1.07 else 0)) :
    |∑ D ∈ univ.powerset, f D| ≤ 65 := by sorry
