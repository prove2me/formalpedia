-- Prove2me | Theorems.hex_0a.hex_8f.Thm_MindUpload_OrderedMotifs_exactTripleCountFromTwoPairTotals
-- name    : MindUpload.OrderedMotifs.exactTripleCountFromTwoPairTotals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:39:26.294482+00:00
-- url     : https://prove2.me/theorems/0a8fba1c-5d1f-56e1-bbf2-6c1796b6f625
-- title:
--   Exact three-event subsequence counts from two pair totals with two middle events
-- statement:
--   OpenRI motivates checking whether reported numerical summaries can come from one common record. Consider a synthetic event trace containing $A$ events of type A, exactly two events of type B, and $C$ events of type C, with distinct time positions. The archived summaries are $X$, the number of pairs with an A before a B, and $Y$, the number with a B before a C. A proposed $Z$ counts triples with an A before a B before a C. Here pairs and triples need not be consecutive.
--
--   Prove that such a trace exists if and only if there are integers $u,v$ satisfying
--   $$
--   \begin{aligned}
--   0&\le u\le\min(X,2A-X), &u&\equiv X\pmod 2,\\
--   0&\le v\le\min(Y,2C-Y), &v&\equiv Y\pmod 2,\\
--   2Z&=XY-uv .
--   \end{aligned}
--   $$
--   For instance, $A=C=X=Y=4$ permits $Z\in\{0,4,6,8\}$, so the interval from the minimum to the maximum is not enough to check a report. The Lean statement represents the trace by counts of A before each B and counts of C after each B; the order and cap inequalities allow those four counts to be realized by placing the A and C events independently in the three blocks separated by the two B events. This is a combinatorial audit of exact event counts, not a claim about causality or missing events.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.OrderedMotifs

-- p,q count prior A events and r,s count later C events at the two B events.
theorem exactTripleCountFromTwoPairTotals (A C X Y Z : ℤ) :
    (∃ p q r s : ℤ, 0 ≤ p ∧ p ≤ q ∧ q ≤ A ∧ 0 ≤ s ∧ s ≤ r ∧ r ≤ C ∧
      p+q = X ∧ r+s = Y ∧ p*r+q*s = Z) ↔
    (∃ u v : ℤ, 0 ≤ u ∧ u ≤ X ∧ u ≤ 2*A-X ∧ 2 ∣ X-u ∧
      0 ≤ v ∧ v ≤ Y ∧ v ≤ 2*C-Y ∧ 2 ∣ Y-v ∧ 2*Z = X*Y-u*v) := by sorry

end MindUpload.OrderedMotifs
