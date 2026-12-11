-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_static_build_quantum
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:18:21.371875+00:00
-- url     : https://prove2.me/submissions/bbcb4a7c-7f25-427a-a827-81bc505ce43c

import Definitions.hex_d1.hex_e7.Def_DynApproxIdx_Main_NativeRunBuildQuantum
import Theorems.hex_c4.hex_5a.Thm_DynApproxIdx_Main_native_dispatch_suspended_static_build
import Theorems.hex_ff.hex_09.Thm_DynApproxIdx_Main_native_link_modular_word_block

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRunBuildQuantum DynApproxIdx.Main.NativeSharedBuildStep
open DynApproxIdx.Main.NativeStaticBuildDispatch (testPC stepCode Summary)
open DynApproxIdx.Main.NativeSavedWordFrame (slot)
set_option maxHeartbeats 1800000

private theorem samePut {w : ℕ} (s : State w) (r i : ℕ) (v : BitVec w) (ne : i≠r) :
    (put s r v).mem i=s.mem i := by simp [put,Function.update_of_ne ne]
private theorem atPut {w : ℕ} (s : State w) (r : ℕ) (v : BitVec w) :
    (put s r v).mem r=v := by simp [put]
private theorem signTest {w : ℕ} (x y : BitVec w) (hx : 2*x.toNat < 2^w) (hy : 2*y.toNat < 2^w) :
    (x-y).msb=decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  by_cases lt : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (show x<y from lt)];omega
  · rw [BitVec.toNat_sub_of_le (show y≤x from Nat.le_of_not_gt lt)];omega

private theorem stableTrans {w : ℕ} {a b c : State w} (ab : Stable a b) (bc : Stable b c) : Stable a c :=
  ⟨bc.1.trans ab.1,bc.2.1.trans ab.2.1,fun i hi=>(bc.2.2 i hi).trans (ab.2.2 i hi)⟩
private theorem stableImage {w f : ℕ} {s d : State w} (floor : 128 ≤ f) (stable : Stable s d) :
    image f d=image f s := by
  funext i
  unfold image
  apply stable.2.2
  right
  unfold mapped slot
  split <;> omega
private theorem changeStart {w f n : ℕ} {s u d : State w} {ops : List NativeSharedBuildStep.Op}
    (floor : 128 ≤ f) (jump : Stable s u) (path : Trace f ops n u d) : Trace f ops n s d := by
  cases path with
  | zero final => exact .zero (stableTrans jump final)
  | more first rest =>
    obtain ⟨o,fetch,registers,access,where_,values,inp,out⟩:=first
    have same := stableImage floor jump
    have pc := congrArg BitVec.toNat (jump.2.2 f (.inr floor))
    have dest (p : ℕ) : o.destination f u p=o.destination f s p := by
      cases o <;> simp [NativeSharedBuildStep.Op.destination,same]
    have effect : o.writes f u=o.writes f s := by
      cases o <;> simp [NativeSharedBuildStep.Op.writes,same]
    rw [pc] at fetch where_
    rw [dest] at where_
    rw [same,effect] at values
    have accessS (r : ℕ) (key : o.indirect=some r) : accessible f (image f s r).toNat := by rw [←same];exact access _ key
    exact .more ⟨o,fetch,registers,accessS,where_,values,inp.trans jump.1,out.trans jump.2.1⟩ rest

private theorem fromSummary {w f : ℕ} {s u d : State w} {ops : List NativeSharedBuildStep.Op} {o : NativeSharedBuildStep.Op}
    (floor : 128 ≤ f) (fetch : ops[(s.mem f).toNat]?=some o)
    (safe : Ready f (s.mem f).toNat o s)
    (out : Summary f (s.mem f).toNat o s u) (same : Stable u d) : Hop f ops s d := by
  refine ⟨o,fetch,safe.regs,safe.heaps,(congrArg BitVec.toNat (same.2.2 f (.inr floor))).trans out.1,?_,
    same.1.trans out.2.2.2.1,same.2.1.trans out.2.2.2.2.1⟩
  rw [stableImage floor same]
  exact out.2.2.1

private theorem guardRun {w f n credit : ℕ} (s : State w)
    (floor : 128 ≤ f) (room : 2*(n+1)<2^w) (ptr : (s.mem 63).toNat=f) (count : (s.mem f).toNat≤n)
    (creditAt : (s.mem 11).toNat=credit) (creditFit : 2*credit<2^w) :
    ∃ (cost : ℕ) (d : State w),cost ≤ (boundTest n).size ∧ Exec (boundTest n) s cost d ∧
      (d.mem 12).msb=decide (0 < credit ∧ (s.mem f).toNat<n) ∧ (d.mem 11).toNat=credit ∧ Stable s d := by
  let a:=put s 8 (s.mem f)
  have read : Exec (.prim (.load 8 63)) s 1 a := .prim (by simp [Prim.eval,ptr,a])
  have startAt : (a.mem 8).toNat=(s.mem f).toNat := by simpa [a] using congrArg BitVec.toNat (atPut s 8 (s.mem f))
  obtain ⟨ticks,u,bound,test,negative,_,ui,uo,memory⟩:=native_dispatch_suspended_static_build.1
    w n (s.mem f).toNat a (by omega) (by omega) startAt
  have noRaw (i : ℕ) (bound : 11 ≤ i) : u.mem i=s.mem i :=
    (memory i bound).trans (samePut _ _ _ _ (by omega))
  let cleared:=put u 12 0
  have clear : Exec zeroFlag u 1 cleared := .prim (by simp [Prim.eval,cleared])
  have kept (i : ℕ) (ne : i≠12) (bound : 11 ≤ i) : cleared.mem i=s.mem i :=
    (samePut _ _ _ _ ne).trans (noRaw _ bound)
  have clean : Stable s cleared := ⟨ui,uo,fun i near=>kept i (by rcases near with rfl|hi <;> omega) (by rcases near with rfl|hi <;> omega)⟩
  have cr : (cleared.mem 11).toNat=credit := (congrArg BitVec.toNat (kept 11 (by decide) (by decide))).trans creditAt
  have oneRead : (cleared.mem 12).toNat=0 := by simp [cleared,put]
  by_cases inProg : (s.mem f).toNat<n
  · let d:=put cleared 12 (cleared.mem 12-cleared.mem 11)
    have mark : Exec (.prim (.sub 12 12 11)) cleared 1 d := .prim rfl
    have yes : (u.mem 10).msb=true := by simp [negative,inProg]
    have sign : (d.mem 12).msb=decide (0 < credit ∧ (s.mem f).toNat<n) := by
      have z : 2*(cleared.mem 12).toNat<2^w := by rw [oneRead];positivity
      have small : 2*(cleared.mem 11).toNat<2^w := cr.symm ▸ creditFit
      change ((put cleared 12 (cleared.mem 12-cleared.mem 11)).mem 12).msb=_
      rw [atPut,signTest _ _ z small,oneRead,cr]
      simp [inProg]
    have left : (d.mem 11).toNat=credit := (congrArg BitVec.toNat (samePut cleared 12 11 _ (by decide))).trans cr
    exact ⟨1+(ticks+(1+(1+1))),d,by simp [boundTest,zeroFlag,Block.size];omega,
      .seq read (.seq test (.yes yes (.seq clear mark))),sign,left,
      clean.1,clean.2.1,fun i hi=>(samePut _ _ _ _ (by rcases hi with rfl|large <;> omega)).trans (clean.2.2 i hi)⟩
  · have no : (u.mem 10).msb=false := by simp [negative,inProg]
    have sign : (cleared.mem 12).msb=decide (0 < credit ∧ (s.mem f).toNat<n) := by simp [cleared,put,inProg]
    exact ⟨1+(ticks+(1+1+1)),cleared,by simp [boundTest,zeroFlag,Block.size];omega,
      .seq read (.seq test (.no no clear)),sign,cr,clean⟩

private theorem burnRun {w credit : ℕ} (s : State w) (positive : 0 < credit) (small : 2*credit<2^w)
    (stored : (s.mem 11).toNat=credit) :
    ∃ d,Exec burn s 2 d ∧ (d.mem 11).toNat=credit-1 ∧ Stable s d := by
  let a:=put s 13 1
  let d:=put a 11 (a.mem 11-a.mem 13)
  have k : (a.mem 11).toNat=credit := by simpa [a,put] using stored
  have unit : (a.mem 13).toNat=1 := by
    change ((put s 13 1).mem 13).toNat=1
    rw [atPut]
    change (BitVec.ofNat w 1).toNat=1
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have out : (d.mem 11).toNat=credit-1 := by
    change ((put a 11 (a.mem 11-a.mem 13)).mem 11).toNat=_
    rw [atPut,BitVec.toNat_sub_of_le (show a.mem 13≤a.mem 11 from by change (a.mem 13).toNat≤(a.mem 11).toNat;omega),k,unit]
  exact ⟨d,.seq (.prim rfl) (.prim rfl),out,rfl,rfl,
    fun i hi=>(samePut _ _ _ _ (by rcases hi with rfl|large <;> omega)).trans (samePut _ _ _ _ (by rcases hi with rfl|large <;> omega))⟩

private theorem loopRun {w f : ℕ} (ops : List NativeSharedBuildStep.Op) (I : State w → Prop)
    (ready : Contract f ops I) :
    ∀ (credit : ℕ) (s : State w),I s → 2*credit<2^w → (s.mem 11).toNat=credit →
    (s.mem 12).msb=decide (0 < credit ∧ (s.mem f).toNat<ops.length) →
    ∃ cost used d,cost ≤ 2+credit*((body ops).size+2) ∧ Exec (repeatSteps ops) s cost d ∧ Finish f credit used ops I s d := by
  intro credit
  induction credit with
  | zero =>
    intro s inv room stored guard
    have no : (s.mem 12).msb=false := by simpa using guard
    exact ⟨2,0,s,by simp,.stop no,le_rfl,by simpa using stored,Or.inr rfl,inv,.zero ⟨rfl,rfl,fun _ _=>rfl⟩⟩
  | succ credit ih =>
    intro s inv room stored guard
    let pc:=(s.mem f).toNat
    obtain ⟨ptr,ceiling⟩:=ready.control s inv
    by_cases inProg : pc<ops.length
    · have yes : (s.mem 12).msb=true := by simpa [pc,inProg] using guard
      let o:=ops[pc]
      have fetch : ops[pc]?=some o := List.getElem?_eq_getElem inProg
      obtain ⟨a,u,aBound,step,summary⟩:=native_dispatch_suspended_static_build.2
        w f pc ops o s fetch ready.ceiling rfl (ready.ready s o inv fetch)
      have invariant := ready.advance s u o inv fetch summary
      have left : (u.mem 11).toNat=credit+1 := by
        have safe : 11∉written f (o.writes f s) := by
          have low := ready.frame.1
          cases h : o.writes f s with
          | none => simp [written,h]
          | some x =>
            change 11∉[mapped f x.1]
            have space : 128 ≤ mapped f x.1 := by unfold mapped slot;split <;> omega
            simp
            omega
        exact (congrArg BitVec.toNat (summary.2.2.2.2.2 11 (by decide) (by have := ready.frame.1;omega) safe)).trans stored
      obtain ⟨v,use,later,stopped⟩:=burnRun u (show 0<credit+1 by omega) room left
      have leftV : (v.mem 11).toNat=credit := by simpa using later
      have alive := ready.stable u v stopped invariant
      obtain ⟨boundPtr,endFits⟩:=ready.control v alive
      obtain ⟨b,z,bBound,test,flag,leftZ,calm⟩:=guardRun v ready.frame.1 ready.ceiling boundPtr endFits leftV (by omega)
      have fc : (z.mem f).toNat=(v.mem f).toNat := congrArg BitVec.toNat (calm.2.2 _ (.inr ready.frame.1))
      rw [←fc] at flag
      obtain ⟨c,used,d,cBound,loop,usedBound,remains,finished,invD,trace⟩:=ih z (ready.stable v z calm alive) (by omega) leftZ flag
      have dc : Stable u z := stableTrans stopped calm
      have hop := fromSummary ready.frame.1 fetch (ready.ready s o inv fetch) summary dc
      refine ⟨1+(a+(2+b))+1+c,used+1,d,?_,.more yes (.seq step (.seq use test)) loop,
        by omega,by simpa [Nat.succ_sub_succ_eq_sub] using remains,?_,invD,.more hop trace⟩
      · have hb : a+(2+b)≤(body ops).size := by simp [body,burn,Block.size];omega
        rw [Nat.succ_mul]
        omega
      · exact finished.imp_right (fun h=>by omega)
    · have no : (s.mem 12).msb=false := by simpa [pc,not_lt_of_ge (Nat.le_of_not_gt inProg)] using guard
      exact ⟨2,0,s,by omega,.stop no,by omega,by simpa using stored,
        .inl (by change pc=ops.length;omega),inv,.zero ⟨rfl,rfl,fun _ _=>rfl⟩⟩

private theorem full : NativeRunBuildQuantum.Run := by
  intro w f credit ops I s ready initial fit stored
  obtain ⟨ptr,ceiling⟩:=ready.control s initial
  obtain ⟨a,u,aBound,guard,runFlag,uCredit,stable⟩:=guardRun s ready.frame.1 ready.ceiling ptr ceiling stored fit
  have updatePC : (u.mem f).toNat=(s.mem f).toNat := congrArg BitVec.toNat (stable.2.2 _ (.inr ready.frame.1))
  rw [←updatePC] at runFlag
  obtain ⟨b,used,d,lBound,loop,usedBound,left,done,inv,trace⟩:=
    loopRun ops I ready credit u (ready.stable s u stable initial) fit uCredit runFlag
  exact ⟨a+b,used,d,by unfold ticks;omega,.seq guard loop,usedBound,left,done,inv,changeStart ready.frame.1 stable trace⟩

theorem solution : NativeRunBuildQuantum.Spec := by
  intro w f credit pc ops I P η c ready inv fits stored entry place
  obtain ⟨cost,used,d,bound,run,condition⟩:=full w f credit ops I (view c) ready inv fits stored
  obtain ⟨exit,viewed,early,coins⟩:=native_link_modular_word_block w (block ops) cost (view c) d run P η pc c place entry rfl
  exact ⟨cost,used,bound,exit,viewed.symm ▸ condition,fun j h=>(early j h).2.2,coins⟩
