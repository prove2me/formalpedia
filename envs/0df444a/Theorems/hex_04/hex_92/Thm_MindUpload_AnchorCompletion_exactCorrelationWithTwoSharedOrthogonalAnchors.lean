-- Prove2me | Theorems.hex_04.hex_92.Thm_MindUpload_AnchorCompletion_exactCorrelationWithTwoSharedOrthogonalAnchors
-- name    : MindUpload.AnchorCompletion.exactCorrelationWithTwoSharedOrthogonalAnchors
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T20:39:46.849529+00:00
-- url     : https://prove2.me/theorems/0492015a-498e-5f34-898e-a9d832739f70
-- title:
--   Exact missing correlation bounds with two shared orthogonal reference signals
-- statement:
--   Two unit-norm readouts $X$ and $Y$ are expressed in a common inner-product space (for example, centered and normalized signals on the same trials). Two shared reference profiles are known and orthonormal. The reported projections of $X$ onto the profiles are $a,p$, and those of $Y$ are $b,q$. Assume $a^2+p^2\le1$ and $b^2+q^2\le1$. The correlation $c=\langle X,Y\rangle$ is not reported. Assume the complement of the two reference profiles has room for at least two residual dimensions and impose no other constraints on the readouts.
--
--   For a proposed $c$, prove that a unit-vector realization exists if and only if
--   $$ (c-ab-pq)^2\le (1-a^2-p^2)(1-b^2-q^2). $$
--   The corresponding interval includes both endpoints, and collapses to a point if either readout is already in the span of the references. In coordinates put the first two axes on the references and place the residual of $X$ on a third axis. The realization can then be written as $X=(a,p,u,0)$ and $Y=(b,q,v,w)$, and the Lean statement asks for precisely these coordinates.
--
--   For example, projections $(3/5,0)$ and $(0,4/5)$ leave $c$ between $-12/25$ and $12/25$. Thus two reference alignments alone need not identify cross-readout agreement. The result is an algebraic consistency check, not a confidence interval. It does not apply to correlations computed from different or unaligned sets of trials, or guarantee recovery of a particular empirical correlation.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.AnchorCompletion

theorem exactCorrelationWithTwoSharedOrthogonalAnchors
    (a b p q c : ℝ) (hA : a^2+p^2 ≤ 1) (hB : b^2+q^2 ≤ 1) :
    (∃ u v w : ℝ,
        a^2+p^2+u^2 = 1 ∧ b^2+q^2+v^2+w^2 = 1 ∧ c = a*b+p*q+u*v) ↔
    (c-a*b-p*q)^2 ≤ (1-a^2-p^2)*(1-b^2-q^2) := by sorry

end MindUpload.AnchorCompletion
