-- Prove2me | Theorems.hex_2c.hex_20.Thm_Sublemma_MO_mo_449289
-- name    : Sublemma.MO.mo_449289
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:40.683924+00:00
-- url     : https://prove2.me/theorems/2c20ac9d-b343-5abd-b5f2-64c7d42cfc3a
-- title:
--   Eight initial values of a sequence commuting with a quadratic map
-- statement:
--   Let $f(n)=(n^2+n+4)/2$ and take $g(1),\ldots,g(8)$ to be $5,9,17,29,47,73,109,155$. These values increase strictly and satisfy
--
--   $$
--   f(n)+1<g(n),\qquad g(n)+1<f(f(n)),\qquad g(n)\ne n
--   $$
--
--   for $1\le n\le8$. For every positive $n$ with $f(n)\le8$, we have $f(g(n))=g(f(n))$.
-- source:
--   https://mathoverflow.net/questions/449289

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_449289 :
  let f (n : ℕ) : ℕ := (n ^ 2 + n + 4) / 2
  let g : ℕ → ℕ := fun n => ([0, 5, 9, 17, 29, 47, 73, 109, 155] : List ℕ).getD n 0
  (∀ n, n ≥ 1 → n ≤ 7 → g n < g (n + 1)) ∧
    (∀ n, n ≥ 1 → n ≤ 8 → f n + 1 < g n ∧ g n + 1 < f (f n) ∧ g n ≠ n) ∧
    (∀ n, n ≥ 1 → f n ≤ 8 → f (g n) = g (f n)) := by sorry
end Sublemma.MO
