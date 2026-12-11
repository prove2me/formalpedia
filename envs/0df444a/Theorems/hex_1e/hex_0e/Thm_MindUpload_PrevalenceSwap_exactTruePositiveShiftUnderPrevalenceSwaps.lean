-- Prove2me | Theorems.hex_1e.hex_0e.Thm_MindUpload_PrevalenceSwap_exactTruePositiveShiftUnderPrevalenceSwaps
-- name    : MindUpload.PrevalenceSwap.exactTruePositiveShiftUnderPrevalenceSwaps
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T22:30:06.712579+00:00
-- url     : https://prove2.me/theorems/1e0ee6a4-913e-52a6-8cbd-6bc6ed9f7c5d
-- title:
--   Exact evaluation sensitivity to prevalence-preserving label corrections
-- statement:
--   In a binary evaluation, a reference annotation may be wrong even if an external audit confirms the total number of positive labels. Keep the classifier predictions fixed. Let $a,b,c,d$ denote true positives, false positives, false negatives and true negatives under the original labels. A correction changes at most $B$ reported positives to negatives and the same number of reported negatives to positives, all on distinct exemplars. Thus the positive count is preserved. All counts and $B$ are nonnegative integers. Let $\delta$ be the change in the true-positive count.
--
--   Prove that the attainable changes are exactly the integers in
--   $$-\min(B,a,d)\le\delta\le\min(B,b,c).$$
--   Every value in the interval must be attainable, including when one of the four cells is empty. In the formal statement, $u,v$ count label changes into and out of the positive class among predicted positives, and $w,z$ are the analogous counts among predicted negatives.
--
--   This gives exact sensitivity of the classifier's precision, recall or $F_1$ when their denominators are positive: both the reference positive count and the predicted positive count are held fixed. It bounds the effect of hypothetical corrections on one evaluation, not apparent accuracy in a new population or the probability of any annotation error.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Tactic.Ring

namespace MindUpload.PrevalenceSwap

theorem exactTruePositiveShiftUnderPrevalenceSwaps
    (a b c d B delta : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (_hB : 0 ≤ B) :
    (∃ u v w z : ℤ,
      0 ≤ u ∧ u ≤ b ∧ 0 ≤ v ∧ v ≤ a ∧
      0 ≤ w ∧ w ≤ d ∧ 0 ≤ z ∧ z ≤ c ∧
      u+w = v+z ∧ v+z ≤ B ∧ delta = u-v) ↔
    -(min B (min a d)) ≤ delta ∧ delta ≤ min B (min b c) := by sorry

end MindUpload.PrevalenceSwap
