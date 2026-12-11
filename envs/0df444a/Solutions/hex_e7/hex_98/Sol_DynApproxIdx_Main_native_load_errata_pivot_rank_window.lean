-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_errata_pivot_rank_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:17.393527+00:00
-- url     : https://prove2.me/submissions/494ec15b-050f-4cd0-9381-832b96ba3b9b

import Definitions.hex_78.hex_11.Def_DynApproxIdx_Main_NativeErrataPivotBucket
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_ab.hex_30.Thm_DynApproxIdx_Main_native_load_errata_subtree_pivot_bucket

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPivotBucket DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

theorem solution : NativeErrataPivotBucket.Spec := by
  constructor
  · intro R table start bank bs ids t tree s ready
    obtain ⟨ta,loPtr,nodePtr,startPtr,bankPtr⟩:=ready.regs
    obtain ⟨loTable,loBank⟩:=ready.spans
    obtain ⟨hiTable,hiBank,hiWeight⟩:=ready.finite
    obtain ⟨i,u,range,pivot,rank,read,ui,uo,preserve⟩:=native_load_errata_subtree_pivot_bucket.1
      R start bs t tree s ready.shape ready.live ready.nodeLo ready.nodeHi loPtr nodePtr ready.lowFit ready.nodeAt
    have tableU : u.mem 3=table := (preserve _ (by decide)).trans ta
    let v:=u.put 40 table
    have set : BEval R (.set 40 (reg 3)) u 1 v := by
      have fit : u.mem 3 < R := tableU.symm ▸ (by omega : table < R)
      have direct : BEval R (.set 40 (reg 3)) u 1 (u.put 40 (u.mem 3)) :=
        .set ⟨Or.inl (by decide),fit⟩
      simpa only [tableU] using direct
    have frame (j : ℕ) (a : j≠40) (b : j≠41) : v.mem j=s.mem j := by
      simpa [v,NatState.put,Function.update_of_ne a] using preserve j b
    have rows : wordsAt v.mem table (NativeErrataBuckets.records start bs) := by
      intro j jb
      exact (frame _ (by omega) (by omega)).trans (ready.rows j jb)
    have ranks : wordsAt v.mem bank ids := by
      intro j jb
      exact (frame _ (by omega) (by omega)).trans (ready.ranks j jb)
    have r41 : v.mem 41=i := by simpa [v,NatState.put] using rank
    have r42 : v.mem 42=start := (frame _ (by decide) (by decide)).trans startPtr
    have r43 : v.mem 43=bank := (frame _ (by decide) (by decide)).trans bankPtr
    obtain ⟨d,run,tag,count,ptr,data,len,di,doo,done⟩:=native_load_errata_rank_bucket.1
      R table start bank i bs ids v ⟨loTable,hiTable,loBank,hiBank,range,hiWeight,ready.keys,ready.massEq,rows,ranks,
        ⟨by simp [v,NatState.put],r41,r42,r43⟩⟩
    refine ⟨i,d,range,pivot,(done 41 (by decide)).trans r41,.seq read (.seq set run),tag,count,ptr,data,len,
      di.trans ui,doo.trans uo,?_⟩
    intro j away
    have apart : j≠40 ∧ j≠41 ∧ j∉NativeErrataBucketInput.scratch := by simpa [scratch] using away
    exact (done j apart.2.2).trans (frame j apart.1 apart.2.1)
  · have one : (Cmd.set 40 (reg 3)).room := by dsimp [Cmd.room,Expr.need];decide
    exact ⟨native_load_errata_subtree_pivot_bucket.2,one,native_load_errata_rank_bucket.2⟩
