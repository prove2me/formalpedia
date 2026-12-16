-- Prove2me | Theorems.hex_05.hex_b8.Thm_Sublemma_MO_mo_218884
-- name    : Sublemma.MO.mo_218884
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:10.869404+00:00
-- url     : https://prove2.me/theorems/05b89d56-a63c-5105-882e-9bbc0178c715
-- title:
--   Total width of vertical strips covering a disk
-- statement:
--   Let $r\ge0$ and $a_i\le b_i$ for a finite family of intervals. If every point $(x,y)$ with $x^2+y^2\le r^2$ has $x$ in some $[a_i,b_i]$, show that $\sum_i(b_i-a_i)\ge2r$.
-- source:
--   https://mathoverflow.net/questions/218884

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory

namespace Sublemma.MO
theorem mo_218884 : ∀ (n : ℕ) (r : ℝ) (a b : Fin n → ℝ),
    0 ≤ r → (∀ i, a i ≤ b i) →
    (∀ x y : ℝ, x^2+y^2 ≤ r^2 → ∃ i, a i ≤ x ∧ x ≤ b i) →
    2*r ≤ ∑ i, (b i - a i) := by sorry
end Sublemma.MO
