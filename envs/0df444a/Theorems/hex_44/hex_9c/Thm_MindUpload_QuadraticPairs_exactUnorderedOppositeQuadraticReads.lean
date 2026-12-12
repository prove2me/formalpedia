-- Prove2me | Theorems.hex_44.hex_9c.Thm_MindUpload_QuadraticPairs_exactUnorderedOppositeQuadraticReads
-- name    : MindUpload.QuadraticPairs.exactUnorderedOppositeQuadraticReads
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T00:36:49.548472+00:00
-- url     : https://prove2.me/theorems/449c3293-8520-5d55-b7c8-9ddfa20dc6f0
-- title:
--   Exact audit of unordered opposite probes for an integer quadratic response
-- statement:
--   A synthetic response curve is $f(t)=c+at+bt^2$ with fixed integer coefficients. The logger retains $(x,y)$ from inputs $+1,-1$ and $(u,v)$ from inputs $+2,-2$, but the sign tag within either pair has been lost. The magnitude tag is known, and the log may order each pair independently. Equal readings are allowed.
--
--   Prove that this log can come from such a curve if and only if all three conditions hold:
--   $$
--   2\mid (x+y),\qquad
--   6\mid(u+v-x-y),\qquad
--   |u-v|=2|x-y|.
--   $$
--   In the formal statement the last condition is written as a disjunction of signed equalities. This is a consistency test for the two unlabeled pairs when an unknown fixed baseline is allowed. It does not recover the sign of $a$ if $a\ne0$, and does not apply to noise, rounding, an unknown magnitude tag or a changing baseline. The opposite probes extend the public Theoretical Research example by preserving their pairing but not their signs.
-- source:
--   https://mind-upload.com/projects/theory/

import Mathlib.Tactic.Ring

namespace MindUpload.QuadraticPairs

theorem exactUnorderedOppositeQuadraticReads (x y u v : ℤ) :
    (∃ a b c : ℤ,
      ((x=c+a+b ∧ y=c-a+b) ∨ (y=c+a+b ∧ x=c-a+b)) ∧
      ((u=c+2*a+4*b ∧ v=c-2*a+4*b) ∨ (v=c+2*a+4*b ∧ u=c-2*a+4*b))) ↔
    (x+y)%2=0 ∧ (u+v-x-y)%6=0 ∧
      (u-v=2*(x-y) ∨ u-v= -2*(x-y)) := by sorry

end MindUpload.QuadraticPairs
