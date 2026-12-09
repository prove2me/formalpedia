-- Prove2me | Theorems.hex_14.hex_f7.Thm_MindUpload_BoundaryRuns_exactBoundaryRunCompatibility
-- name    : MindUpload.BoundaryRuns.exactBoundaryRunCompatibility
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T16:39:03.214175+00:00
-- url     : https://prove2.me/theorems/14f75184-037d-5ea0-aeec-e8afe6d74178
-- title:
--   Exact burst-count compatibility from active time and unequal boundary limits
-- statement:
--   A validation trace labels each tick active or inactive. The retained summary gives the number $N_1$ of active ticks and $N_0$ of inactive ticks, and says that the trace starts and ends inactive. A burst is a maximal nonempty active run. A candidate trace has $r\ge1$ bursts, each with length in $[a,A]$. Inactive runs between two bursts have lengths in $[b,B]$. The first and last inactive runs may be truncated by the window; the first has length in $[1,L]$ and the last in $[1,R]$. All quantities are integers, with $1\le a\le A$, $1\le b\le B$, and $L,R\ge1$.
--
--   Prove that a compatible trace with exactly $r$ bursts exists if and only if
--   $$
--   ra\le N_1\le rA,\qquad
--   2+(r-1)b\le N_0\le L+(r-1)B+R.
--   $$
--   Equivalently, the criterion tests a candidate count $2r$ of state changes. For example, with $a=2,A=3,b=2,B=4,L=1,R=2$ and $N_1=6,N_0=6$, both two and three bursts are compatible. The total time spent active alone cannot tell them apart.
--
--   The cited validation guide includes state-transition checks for held-out activity. This result is for ideal binary labels without detection error, fixed duration bounds, and at least one active run. It does not infer the actual burst ordering or establish biological correspondence.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace MindUpload.BoundaryRuns

def Uniform (runs lo hi count : ℕ) (xs : List ℕ) : Prop :=
  xs.length = runs ∧ xs.sum = count ∧ ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

def Compatible (r ones zeros a A b B L R : ℕ) : Prop :=
  ∃ (on interior : List ℕ) (first last : ℕ),
    Uniform r a A ones on ∧ Uniform (r-1) b B interior.sum interior ∧
    1 ≤ first ∧ first ≤ L ∧ 1 ≤ last ∧ last ≤ R ∧
    first + interior.sum + last = zeros

end MindUpload.BoundaryRuns

namespace MindUpload.BoundaryRuns

theorem exactBoundaryRunCompatibility (r ones zeros a A b B L R : ℕ)
    (hr : 1 ≤ r) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hA : a ≤ A)
    (hB : b ≤ B) (hL : 1 ≤ L) (hR : 1 ≤ R) :
    Compatible r ones zeros a A b B L R ↔
      (r*a ≤ ones ∧ ones ≤ r*A) ∧
      (2 + (r-1)*b ≤ zeros ∧ zeros ≤ L + (r-1)*B + R) := by sorry

end MindUpload.BoundaryRuns
