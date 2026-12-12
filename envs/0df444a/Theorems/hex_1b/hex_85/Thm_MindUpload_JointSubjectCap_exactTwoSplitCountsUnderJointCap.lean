-- Prove2me | Theorems.hex_1b.hex_85.Thm_MindUpload_JointSubjectCap_exactTwoSplitCountsUnderJointCap
-- name    : MindUpload.JointSubjectCap.exactTwoSplitCountsUnderJointCap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T10:39:41.010542+00:00
-- url     : https://prove2.me/theorems/1b85c4d7-74ae-5a05-a7e0-8513c97a88d4
-- title:
--   Exact window-count audit under a joint per-participant cap across training and test
-- statement:
--   An anonymized EEG split report gives $T$ training-only participants, $E$ test-only participants, and $K$ participants occurring in both sets. Every represented participant has at least one window on each side where they occur, and the combined number of windows for any one participant is at most $R+2$, for a known nonnegative integer $R$. Subtract the mandatory $T+K$ training windows and $E+K$ test windows from the reported totals, respectively. Let $A,B$ be the resulting nonnegative numbers of additional windows.
--
--   Prove that the reports are compatible with a participant-level assignment exactly when
--   $$
--   A\le T(R+1)+KR,\qquad B\le E(R+1)+KR,\qquad A+B\le (T+E)(R+1)+KR.
--   $$
--   The lists in the formal statement allocate additional windows to individual participants; the paired list assigns both counts for participants in both sets. The joint inequality is necessary even if both per-side bounds hold: a single shared participant with a cap of four windows cannot contribute three windows on each side. This checks only numerical consistency under a joint count cap; it does not identify any individual or establish that the resulting evaluation is leakage-free.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace MindUpload.JointSubjectCap

theorem exactTwoSplitCountsUnderJointCap (T E K R A B : ℕ) :
    (∃ xs ys : List ℕ, ∃ zs : List (ℕ × ℕ),
      xs.length = T ∧ ys.length = E ∧ zs.length = K ∧
      (∀ x ∈ xs, x ≤ R+1) ∧ (∀ y ∈ ys, y ≤ R+1) ∧
      (∀ z ∈ zs, z.1+z.2 ≤ R) ∧
      xs.sum + (zs.map Prod.fst).sum = A ∧
      ys.sum + (zs.map Prod.snd).sum = B) ↔
    A ≤ T*(R+1)+K*R ∧ B ≤ E*(R+1)+K*R ∧
      A+B ≤ T*(R+1)+E*(R+1)+K*R := by sorry

end MindUpload.JointSubjectCap
