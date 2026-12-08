-- Prove2me | Theorems.hex_17.hex_0c.Thm_MindUpload_RelayPath_sharpTwoStepPathExtrema
-- name    : MindUpload.RelayPath.sharpTwoStepPathExtrema
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T08:33:12.494154+00:00
-- url     : https://prove2.me/theorems/170ca895-708c-5c05-881a-c0ff5832d6b8
-- title:
--   Sharp two-hop path bounds from pooled relay wiring counts
-- statement:
--   Consider a three-layer directed circuit with exactly two relays in the middle layer. Edges go only from sources to relays and from relays to sinks. We count two-edge paths with their actual edges, allowing different paths to share endpoints. The wiring audit retains only the total number $A$ of incoming relay edges, the total number $B$ of outgoing relay edges, and the number $C$ of edges incident to relay 1. Assume $A,B,C$ are nonnegative integers with $C\le A+B$. Treat the four edge counts as unrestricted nonnegative integers subject to these totals; no additional per-relay capacity limits are imposed.
--
--   If relay 1 has $x$ incoming edges, its outgoing count is $C-x$ and relay 2 has incoming and outgoing counts $A-x$ and $B-C+x$. The number of two-edge paths is
--   $$F(x)=x(C-x)+(A-x)(B-C+x).$$
--   Set $L=\max(0,C-B)$, $U=\min(A,C)$, and
--   $$P=\max\!\left(L,\min\!\left(U,\left\lfloor\frac{A+2C-B+2}{4}\right\rfloor\right)\right).$$
--   Prove that $L,U,P$ are feasible, and that every feasible wiring has between $\min(F(L),F(U))$ and $F(P)$ two-edge paths. Thus both bounds are sharp, including the integer rounding in the upper bound. They are not a claim that all intermediate path counts occur.
--
--   For $A=B=C=4$, $x=0$ gives no path but $x=2$ gives eight. The same three structural counts therefore need not preserve the two-step sum in a unit-weight linear model. This model isolates a single ambiguity relevant to the site's connectivity-error tests. It does not measure neural function or address signed weights, feedback, model refitting, or edge capacities beyond these counts.
-- source:
--   https://mind-upload.com/future.html

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.RelayPath

theorem sharpTwoStepPathExtrema (A B C : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hT : C ≤ A+B) :
    let feasible := fun x : ℤ => 0 ≤ x ∧ 0 ≤ C-x ∧ 0 ≤ A-x ∧ 0 ≤ B-C+x
    let paths := fun x : ℤ => x*(C-x)+(A-x)*(B-C+x)
    let lo := max 0 (C-B)
    let hi := min A C
    let peak := max lo (min hi ((A+2*C-B+2)/4))
    feasible lo ∧ feasible hi ∧ feasible peak ∧
    (∀ x, feasible x → min (paths lo) (paths hi) ≤ paths x ∧ paths x ≤ paths peak) := by sorry

end MindUpload.RelayPath
