-- Prove2me | Theorems.hex_24.hex_9e.Thm_ssc_tm_native_assignment_fold
-- name    : ssc_tm_native_assignment_fold
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:57.358158+00:00
-- url     : https://prove2.me/theorems/249e2b5f-3ea8-57ca-9a31-ac3e9edc8d54
-- title:
--   Exhaustive iteration with independently bounded callback space
-- statement:
--   The routine executes a separately verified machine on each binary assignment. Its tape peak is the maximum of callback and counter workspace.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_42.hex_09.Def_SscWorkflowAssignment

open Ssc Ssc.StackCode Ssc.StackCode.Workflow Ssc.WordCode Ssc.WordCode.Resources
open OAI.Algorithms.SubexponentialSAT

theorem ssc_tm_native_assignment_fold {v : ℕ} (e : WordVisit.Slots v) (body : Routine (v+3)) :
    ∃ d : ℕ, ∀ (w B S H : ℕ) (I : ℕ→Store v→Prop) (s : Store v),
    let increment := Assignment.advance e
    let peak := max S ((v+3)*(B+1)+B^d+1)
    2≤B → I 0 s → (s (e 0)).length=w → bitsValue (s (e 0))=0 →
    (∀ j a, j<2^w → I j a → (a (e 0)).length=w → bitsValue (a (e 0))=j →
      ∃ (t : ℕ) (b : Store v), t≤H ∧ body.Returns S (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore b) ∧
        b (e 0)=a (e 0) ∧ Fits b B ∧ I (j+1) (increment.proc.result b)) →
    ∃ (t : ℕ) (out : Store v), t≤(H+B^d+3)*2^w ∧
      (Assignment.routine e body).Returns peak (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      I (2^w) out ∧ out (e 3)=[] ∧ bitsValue (out (e 0))=0 := by sorry
