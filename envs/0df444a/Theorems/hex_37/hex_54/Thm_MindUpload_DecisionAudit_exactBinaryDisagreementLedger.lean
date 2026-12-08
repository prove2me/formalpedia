-- Prove2me | Theorems.hex_37.hex_54.Thm_MindUpload_DecisionAudit_exactBinaryDisagreementLedger
-- name    : MindUpload.DecisionAudit.exactBinaryDisagreementLedger
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T06:31:42.748494+00:00
-- url     : https://prove2.me/theorems/375444a9-2895-5c46-87af-c50e37d5e45c
-- title:
--   Which pairwise disagreement reports can come from three binary decoders on the same windows?
-- statement:
--   Three binary decoders $A,B,C$ are evaluated on the same $n$ held-out EEG windows, with no abstentions. A report lists $a$ disagreements between $A$ and $B$, $b$ between $A$ and $C$, $c$ between $B$ and $C$, and $w$ windows with unanimous decisions. All four counts are nonnegative integers.
--
--   Prove that a table of $n$ binary decision triples with exactly these counts exists if and only if
--   $$a\le b+c,\qquad b\le a+c,\qquad c\le a+b,\qquad 2w+a+b+c=2n.$$
--   Thus the three pairwise counts determine the unanimous count whenever the reports are compatible. Include the empty cohort case.
--
--   This is a consistency check motivated by NeuroCore's public evaluation for previously unseen participants and its interest in separating the contribution of EEG from other inputs. The result concerns variants evaluated on the same windows; it is not an accuracy claim, an independence claim, or a rule for multiclass outputs.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Count

namespace MindUpload.DecisionAudit

abbrev Row := Bool × Bool × Bool

def dAB (xs : List Row) := xs.countP (fun x => x.1 != x.2.1)
def dAC (xs : List Row) := xs.countP (fun x => x.1 != x.2.2)
def dBC (xs : List Row) := xs.countP (fun x => x.2.1 != x.2.2)
def unanimous (xs : List Row) := xs.countP (fun x => (x.1 == x.2.1) && (x.1 == x.2.2))

theorem exactBinaryDisagreementLedger (n a b c w : ℕ) :
    (∃ xs : List Row, xs.length = n ∧
      dAB xs = a ∧ dAC xs = b ∧ dBC xs = c ∧ unanimous xs = w) ↔
    a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧ 2*w+a+b+c = 2*n := by sorry

end MindUpload.DecisionAudit
