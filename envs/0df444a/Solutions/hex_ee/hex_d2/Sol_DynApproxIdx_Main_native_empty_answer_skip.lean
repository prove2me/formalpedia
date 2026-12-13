-- Prove2me | solution 1 for DynApproxIdx.Main.native_empty_answer_skip
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:17:30.592765+00:00
-- url     : https://prove2.me/submissions/1dca6c8f-7f96-4151-9a03-f4c073d5ebec

import Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip
import Theorems.hex_bd.hex_fa.Thm_DynApproxIdx_Main_native_oversized_query_answer_empty
import Theorems.hex_38.hex_72.Thm_DynApproxIdx_Main_native_materialize_raw_text_snapshot
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeEmptyAnswerSkip
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem solution : NativeEmptyAnswerSkip.Spec := by
  constructor
  · intro R n k P T κ s input
    have nText : n=T.length := input.registers.2.1
    have answer : AnswerOK k P T [] κ := by
      apply native_oversized_query_answer_empty
      · intro kind
        have long := input.long
        cases κ with
        | oneH => simpa [cutoff,ShortWindow.canEdit,nText] using long
        | allH => simpa [cutoff,ShortWindow.canEdit,nText] using long
        | oneE => simp at kind
        | allE => simp at kind
      · intro kind
        have long := input.long
        cases κ with
        | oneH => simp at kind
        | allH => simp at kind
        | oneE => simpa [cutoff,ShortWindow.canEdit,nText] using long
        | allE => simpa [cutoff,ShortWindow.canEdit,nText] using long
    have smallFlag : (reg 58).small R s.mem :=
      ⟨Or.inl (by decide),by rw [input.oversized]; exact Nat.lt_of_lt_of_le (by decide) input.registers.1⟩
    have smallZero : (0:Expr).small R s.mem := by
      change 0<R
      exact Nat.lt_of_lt_of_le (by decide) input.registers.1
    have run : BEval R program s 1 s := by
      exact .yes ⟨smallZero,smallFlag⟩ (by simp [Expr.eval,input.oversized]) (.skip s)
    exact ⟨s,run,answer,rfl⟩
  · dsimp [program,Cmd.room,Expr.need,NativeSnapshotFallback.program]
    exact ⟨⟨by decide,by decide⟩,trivial,⟨native_materialize_raw_text_snapshot.2,native_exact_raw_query_search.1.2⟩⟩
