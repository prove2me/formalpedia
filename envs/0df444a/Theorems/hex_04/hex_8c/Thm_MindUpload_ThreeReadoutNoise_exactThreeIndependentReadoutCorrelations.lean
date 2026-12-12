-- Prove2me | Theorems.hex_04.hex_8c.Thm_MindUpload_ThreeReadoutNoise_exactThreeIndependentReadoutCorrelations
-- name    : MindUpload.ThreeReadoutNoise.exactThreeIndependentReadoutCorrelations
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T14:58:09.802972+00:00
-- url     : https://prove2.me/theorems/048c18f5-4f33-5bcc-b06f-a887e609167c
-- title:
--   Exact consistency test for three unequal independent binary readout reliabilities
-- statement:
--   Three binary readouts observe the same latent sign. Each readout independently flips that sign with a fixed probability between zero and one half, independent also of the latent state. The corresponding sign reliabilities $x,y,z$ are the means of the three error signs, so they lie in $[0,1]$. The exact pairwise expectations of the products of reported signs are $a=xy$, $b=xz$, and $c=yz$. Suppose all three expectations are strictly positive.
--
--   Prove that the measurements are compatible with the independent-error model if and only if
--   $$ab\le c,\qquad ac\le b,\qquad bc\le a.$$
--   The check concerns raw sign-product expectations, not centered sample correlations. It allows different error rates for the three channels but not dependent errors or an error rate worse than chance. Compatibility is not proof that the independence assumptions are true; a measurement equal to zero needs a separate analysis.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace MindUpload.ThreeReadoutNoise

theorem exactThreeIndependentReadoutCorrelations
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧
        x*y=a ∧ x*z=b ∧ y*z=c) ↔
      a*b ≤ c ∧ a*c ≤ b ∧ b*c ≤ a := by sorry

end MindUpload.ThreeReadoutNoise
