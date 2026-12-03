-- Prove2me | Theorems.hex_3f.hex_c8.Thm_MindUploadWiring_class_balanced_rewiring_sharp_preactivation_bound
-- name    : MindUploadWiring.class_balanced_rewiring_sharp_preactivation_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T05:36:44.464639+00:00
-- url     : https://prove2.me/theorems/3fc86944-51af-5c7b-83dc-22b4b7c88ffe
-- title:
--   Exact one-receiver input error under class-balanced weight changes
-- statement:
--   Consider one receiving row of a finite weighted model. Partition its input coordinates into classes $B_c$. Let $w_{cj}$ be the change in the weight of input $j$ in class $c$ and impose the stronger balance control
--   $$\sum_{j\in B_c}w_{cj}=0\quad\text{for each }c.$$
--   Each input may vary independently within a box, $|x_{cj}-m_c|\le r_c$ for a fixed class midpoint $m_c$ and radius $r_c\ge 0$. Prove that the maximum attainable absolute preactivation change is
--   $$\sum_c r_c\sum_{j\in B_c}|w_{cj}|,$$
--   and exhibit an input attaining that value with positive sign when the value is nonzero.
--
--   This is a controlled fixed-parameter mathematical model related to the site's C3 comparison. A degree-preserving shuffle need not preserve the total incoming weight separately in each class. The maximum concerns one receiver, not a common maximizing input across receivers or an equality after a nonlinear activation.
-- source:
--   mind-upload.com, Research guide, C3 constrained shuffles and fixed-parameter/no-refit comparisons, https://mind-upload.com/action.html . This specific class-wise balance and box assumption is a mathematical specialization, not an assertion that every degree- or type-preserving shuffle satisfies it. Related but different baseline: Theoretical Research T7, https://mind-upload.com/projects/theory/#formal-program .

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MindUploadWiring
theorem class_balanced_rewiring_sharp_preactivation_bound
    (k : Nat) (n : Fin k → Nat)
    (w : (i : Fin k) → Fin (n i) → ℝ) (m r : Fin k → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hbal : ∀ i, ∑ j, w i j = 0) :
    let effect : ((i : Fin k) → Fin (n i) → ℝ) → ℝ :=
      fun x => ∑ i, ∑ j, w i j * x i j
    let bound : ℝ := ∑ i, r i * (∑ j, |w i j|)
    (∀ x, (∀ i j, |x i j - m i| ≤ r i) → |effect x| ≤ bound) ∧
      ∃ x, (∀ i j, |x i j - m i| ≤ r i) ∧ effect x = bound := by sorry
end MindUploadWiring
