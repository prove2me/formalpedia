-- Prove2me | Theorems.hex_23.hex_47.Thm_MindUpload_MatchRepair_exactSingleSwapRepair
-- name    : MindUpload.MatchRepair.exactSingleSwapRepair
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T10:38:45.687302+00:00
-- url     : https://prove2.me/theorems/234786a8-377b-5f3f-9e3c-8558dce040f4
-- title:
--   Exact repair of one suspect swap contrast in a four-individual validation
-- statement:
--   Four individual-specific models are evaluated on held-out trials from four individuals using comparable scores. For individuals $i$ and $j$, the swap contrast is the sum of the two own-model scores minus the sum of the two exchanged-model scores. For this deterministic audit, posit a signed additive model: each true swap contrast has the form $g_i+g_j$, where $g_i$ is an individual contribution. All quantities are rational. The six reported contrasts are $p,q,r,s,t,u$ for pairs $12,34,13,24,14,23$, in that order. At most one entry may have suffered an arbitrary reporting error.
--
--   Prove that all compatible true contrast records can be found by this exact rule. Group the entries into $(p,q)$, $(r,s)$ and $(t,u)$ and compute
--   $$
--   S_1=p+q,\qquad S_2=r+s,\qquad S_3=t+u.
--   $$
--   For each choice of one group, if the two other sums agree at $S$, keep the other four entries and replace either chosen entry by $S$ minus its partner in that group. The union of these records, including the unmodified report when it fits, is exactly the set of rational additive records differing in at most one entry.
--
--   In particular, distinct sums rule out a single reporting error under the additive model; if exactly two sums agree, the odd group is identified but its two entries cannot in general be distinguished without another check. For example, $(1,1,2,2,0,4)$ has two possible repairs: replace the first entry by $3$, or replace the second entry by $3$.
--
--   The public validation guide motivates comparison on matched held-out trials, not the additivity premise. The check is a consistency test for that premise under a single reporting error, not evidence that a real individual effect is additive or that genuine pair interactions are transcription errors.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUpload.MatchRepair

structure Ledger where
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ
  t : ℚ
  u : ℚ

def Fits (v : Ledger) : Prop :=
  ∃ a b c d : ℚ, v.p = a+b ∧ v.q = c+d ∧ v.r = a+c ∧
    v.s = b+d ∧ v.t = a+d ∧ v.u = b+c

def Near (v w : Ledger) : Prop :=
  (∃ x, w = { v with p := x }) ∨ (∃ x, w = { v with q := x }) ∨
  (∃ x, w = { v with r := x }) ∨ (∃ x, w = { v with s := x }) ∨
  (∃ x, w = { v with t := x }) ∨ (∃ x, w = { v with u := x })

def Candidates (v w : Ledger) : Prop :=
  (v.r + v.s = v.t + v.u ∧
    (w = { v with p := v.r + v.s - v.q } ∨
     w = { v with q := v.r + v.s - v.p })) ∨
  (v.p + v.q = v.t + v.u ∧
    (w = { v with r := v.p + v.q - v.s } ∨
     w = { v with s := v.p + v.q - v.r })) ∨
  (v.p + v.q = v.r + v.s ∧
    (w = { v with t := v.p + v.q - v.u } ∨
     w = { v with u := v.p + v.q - v.t }))

end MindUpload.MatchRepair

namespace MindUpload.MatchRepair

theorem exactSingleSwapRepair (v w : Ledger) :
    (Near v w ∧ Fits w) ↔ Candidates v w := by sorry

end MindUpload.MatchRepair
