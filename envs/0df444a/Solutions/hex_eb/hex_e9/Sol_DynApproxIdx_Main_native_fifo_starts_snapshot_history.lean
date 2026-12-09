-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_starts_snapshot_history
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:16:14.279653+00:00
-- url     : https://prove2.me/submissions/d38f8899-0724-4fcc-8814-c0ba81cbbe91

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory
import Theorems.hex_42.hex_0d.Thm_DynApproxIdx_Main_native_fifo_snapshot_arena_cycle
import Theorems.hex_05.hex_74.Thm_DynApproxIdx_Main_native_fifo_snapshot_resident_words
import Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

theorem solution (worker : FrozenSnapshotSpec) (R : Program) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (f : FrozenTask) (current:2 ≤ now) (drift:old ≤ now+phaseLength old)
    (before:f.base.length ≤ old) (arrivals:f.logRev.length ≤ phaseLength old) (oldFit:old ≤ maxLen k σ) (nowFit:now ≤ maxLen k σ) (c : BankConfig w) :
    let a:=physical w swapped;let st:=workerView c 0
    Seed a st f.base f.logRev.reverse → Frozen a st f.base f.logRev.reverse → EditArray st a.active a.size f.view.length [] → Confined a st →
    Pointers a c.cpu.mem → c.cpu.mem Reg.workQuota=BitVec.ofNat w (History.quota now) → c.cpu.mem Reg.workReady=0 →
    SourcePCMarks c (workerMarks R) seededSnapshot.length 0 →
    ∃ h : History w,h.swapped=swapped ∧ h.previousScale=old ∧ h.origin=st ∧ h.Launch k σ f now ∧ h.AtAge R now 0 f [] c :=by
  intro a st seed frozen clear confined pointers quota ready marks
  have semantic:f.view=f.logRev.reverse.foldl (fun x o=>o.apply x) f.base:=(materialize_phase_edit_log f.base f.logRev.reverse).1
  obtain ⟨N,deadline,live,_,blocked,_,_,_,_,peak⟩:=native_fifo_snapshot_arena_cycle worker k w σ wide swapped old now f.base f.logRev.reverse [] current drift before (by simpa) oldFit (fun _=>0) st seed frozen (by rwa [←semantic]) confined
  let h:History w:=⟨swapped,old,st,N⟩
  have startCells:=native_fifo_snapshot_resident_words a st f.base f.logRev.reverse [] f.view.length frozen clear confined
  have zeroInput:st.input=[]:=rfl
  have l:h.Launch k σ f now:=by
    refine ⟨current,oldFit,nowFit,drift,before,arrivals,seed,frozen,clear,confined,deadline,live,blocked,fun j hj=>(peak j hj).1.trans zeroInput,?_⟩
    intro j hj
    have ub:=(peak j hj).2.2.2
    exact ub.trans ((add_le_add startCells (le_refl _)).trans (by push_cast;norm_cast;simp;omega))
  have first:0 < History.first now:=by unfold History.first phaseLength;omega
  have atZero:h.spent now 0=0:=by simp [History.spent,History.remaining,PhaseSlicing.remaining,Nat.not_le.mpr first]
  have ready0:h.ready now 0=false:=by simp [History.ready,PhaseSlicing.ready,Nat.not_le.mpr first]
  refine ⟨h,rfl,rfl,rfl,l,pointers,quota,by rwa [ready0],?_,?_,clear⟩
  · rw [atZero];exact marks
  · intro j _;rw [atZero];rfl
