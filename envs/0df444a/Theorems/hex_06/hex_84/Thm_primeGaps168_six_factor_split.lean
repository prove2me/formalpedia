-- Prove2me | Theorems.hex_06.hex_84.Thm_primeGaps168_six_factor_split
-- name    : primeGaps168_six_factor_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:37:58.948396+00:00
-- url     : https://prove2.me/theorems/0684f1b0-4cc1-5fc6-b0c6-a8a593040271
-- title:
--   Four regions for six ordered factors in rows 16 and 17 of PrimeGaps168
-- statement:
--   Suppose $a\le 0.45$ and $1-2a\le b\le c\le d\le e\le f\le g$ with sum one. Each of $f+g,b+g,e+g,b+c+f,c+d+f,c+e+f,d+e+f$ lies outside $[a,1-a]$. Prove at least one of the following holds.
--   1. Both $f+g$ and $d+e+f$ are below $a$.
--   2. $c+d+e+f<a$.
--   3. Both $f-e$ and $g-f$ exceed $1-2a$.
--   4. $e-d>1-2a$.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=16 and 17, j=4, N=6). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L48.

import Mathlib

theorem primeGaps168_six_factor_split (a b c d e f g : ℝ) (ha : a ≤ 0.45)
    (hl : 1-2*a ≤ b) (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d ≤ e)
    (h4 : e ≤ f) (h5 : f ≤ g) (hs : b+c+d+e+f+g = 1)
    (p : f+g < a ∨ 1-a < f+g)
    (q : b+g < a ∨ 1-a < b+g)
    (r : e+g < a ∨ 1-a < e+g)
    (t : b+c+f < a ∨ 1-a < b+c+f)
    (u : c+d+f < a ∨ 1-a < c+d+f)
    (v : c+e+f < a ∨ 1-a < c+e+f)
    (w : d+e+f < a ∨ 1-a < d+e+f) :
    (f+g < a ∧ d+e+f < a) ∨
    c+d+e+f < a ∨
    (1-2*a < f-e ∧ 1-2*a < g-f) ∨
    1-2*a < e-d := by sorry
