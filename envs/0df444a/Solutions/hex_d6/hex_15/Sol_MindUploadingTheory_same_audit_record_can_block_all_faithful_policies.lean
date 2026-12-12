-- Prove2me | solution 1 for MindUploadingTheory.same_audit_record_can_block_all_faithful_policies
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:12:42.389531+00:00
-- url     : https://prove2.me/submissions/4753607e-b7b4-4091-8863-3b02e8be24ae

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

open MindUploadingTheory

theorem solution :
    ¬ ∃ permit : Set Unit,
      MUTUpdateSafe
        (fun s : Unit × Bool => fun a : Bool => (s.1, a))
        (fun (_ : Unit × Bool) (_ : Bool) => ())
        {v : Bool | v = false} permit ∧
      MUTUpdateFaithful
        (fun (_ : Unit × Bool) (_ : Bool) => ())
        {v : Bool | v = false}
        (fun (_ : Unit × Bool) (a : Bool) => a = false) permit := by
  rintro ⟨permit, hsafe, hfaith⟩
  have hunit : () ∈ permit := hfaith ((), false) false rfl rfl
  have hbad : true = false := hsafe ((), false) true rfl hunit
  exact Bool.noConfusion hbad
