-- Prove2me | solution 1 for DynApproxIdx.Main.native_dispatch_suspended_static_build
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:17:43.224482+00:00
-- url     : https://prove2.me/submissions/849ef4db-4813-4f95-8402-312455140e31

import Definitions.hex_46.hex_cc.Def_DynApproxIdx_Main_NativeStaticBuildDispatch
import Theorems.hex_7f.hex_05.Thm_DynApproxIdx_Main_native_step_suspended_shared_build

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeStaticBuildDispatch DynApproxIdx.Main.NativeSharedBuildStep
open DynApproxIdx.Main.NativeSavedWordFrame (slot Frame)
set_option maxHeartbeats 1500000

private theorem samePut {w : ℕ} (s : State w) (r i : ℕ) (v : BitVec w) (ne : i≠r) :
    (put s r v).mem i=s.mem i := by simp [put,Function.update_of_ne ne]
private theorem atPut {w : ℕ} (s : State w) (r : ℕ) (v : BitVec w) :
    (put s r v).mem r=v := by simp [put]

private theorem constRun {w : ℕ} (s : State w) (r n : ℕ) :
    ∃ (ticks : ℕ) (d : State w),ticks≤(constCode r n).size ∧ Exec (constCode r n) s ticks d ∧
      d.mem r=BitVec.ofNat w n ∧ Frame s d [r,r+1] := by
  rw [constCode]
  split
  next hz =>
    subst n
    exact ⟨1,put s r 0,le_rfl,.prim (by simp [Prim.eval]),by simp [atPut],rfl,rfl,
      fun i off=>samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))⟩
  split
  next ho =>
    subst n
    exact ⟨1,put s r 1,le_rfl,.prim rfl,by simp [atPut],rfl,rfl,
      fun i off=>samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))⟩
  next hz ho =>
    obtain ⟨ticks,u,bound,ran,result,ui,uo,heapU⟩:=constRun s r (n/2)
    let twice:=put u r (u.mem r+u.mem r)
    have hTwo : twice.mem r=BitVec.ofNat w (n/2+n/2) := by
      simp only [twice,atPut,result,BitVec.ofNat_add]
    have double : Exec (.prim (.add r r r)) u 1 twice := .prim rfl
    have heapTwo (i : ℕ) (off : i∉([r,r+1] : List ℕ)) : twice.mem i=s.mem i :=
      (samePut _ _ _ _ (fun h=>off (h ▸ List.Mem.head _))).trans (heapU i off)
    by_cases odd : n%2=1
    · simp only [odd,if_true]
      let one:=put twice (r+1) 1
      let d:=put one r (one.mem r+one.mem (r+1))
      have digit : Exec (.prim (.one (r+1))) twice 1 one := .prim rfl
      have appendBit : Exec (.prim (.add r r (r+1))) one 1 d := .prim rfl
      refine ⟨ticks+(1+(1+1)),d,?_,.seq ran (.seq double (.seq digit appendBit)),?_,ui,uo,?_⟩
      · simp only [Block.size];omega
      · have idx : r≠r+1 := by omega
        have addBit : n=n/2+n/2+1 := by omega
        change (put one r (one.mem r+one.mem (r+1))).mem r=_
        rw [atPut,show one.mem r=twice.mem r from samePut _ _ _ _ idx,
          show one.mem (r+1)=1 from atPut _ _ _,hTwo]
        change BitVec.ofNat w (n/2+n/2)+BitVec.ofNat w 1=BitVec.ofNat w n
        rw [←BitVec.ofNat_add,←addBit]
      · intro i off
        have p : i≠r := fun eq=>off (eq ▸ List.Mem.head _)
        have q : i≠r+1 := fun eq=>off (eq ▸ List.Mem.tail _ (List.Mem.head _))
        exact (samePut _ _ _ _ p).trans ((samePut _ _ _ _ q).trans (heapTwo i off))
    · simp only [odd,if_false]
      refine ⟨ticks+(1+0),twice,?_,.seq ran (.seq double (.skip _)),?_,ui,uo,heapTwo⟩
      · simp only [Block.size];omega
      · rw [hTwo]
        congr 1
        omega
termination_by n
decreasing_by omega

private theorem signTest {w : ℕ} (x y : BitVec w) (hx : 2*x.toNat < 2^w) (hy : 2*y.toNat < 2^w) :
    (x-y).msb=decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  by_cases lt : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (show x<y from lt)];omega
  · rw [BitVec.toNat_sub_of_le (show y≤x from Nat.le_of_not_gt lt)];omega

private def Stable {w : ℕ} (s u : State w) : Prop :=
  u.input=s.input ∧ u.output=s.output ∧ ∀i,11 ≤ i → u.mem i=s.mem i

private theorem compareRun {w : ℕ} (p j : ℕ) (s : State w) (room : 2*p < 2^w) (large : 2*j < 2^w)
    (probe : (s.mem 8).toNat=j) :
    ∃ n u,n≤(testPC p).size ∧ Exec (testPC p) s n u ∧
      (u.mem 10).msb=decide (j < p) ∧ (u.mem 8).toNat=j ∧ Stable s u := by
  obtain ⟨ticks,a,bound,ran,value,ai,ao,heap⟩:=constRun s 9 p
  let u:=put a 10 (a.mem 8-a.mem 9)
  have f8 : (a.mem 8).toNat=j := (congrArg BitVec.toNat (heap 8 (by decide))).trans probe
  have f9 : (a.mem 9).toNat=p := by rw [value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt];omega
  have sign : ((u.mem 10).msb)=decide (j < p) := by
    change ((put a 10 (a.mem 8-a.mem 9)).mem 10).msb=_
    rw [atPut,signTest _ _ (f8.symm ▸ large) (f9.symm ▸ room),f8,f9]
  refine ⟨ticks+1,u,by simp [testPC,Block.size];omega,.seq ran (.prim rfl),sign,
    (congrArg BitVec.toNat (samePut _ _ _ _ (by decide))).trans f8,ai.symm,ao.symm,?_⟩
  intro i hi
  exact (samePut _ _ _ _ (by omega)).trans (heap _ (by simp;omega))

private theorem imageStable {w f : ℕ} {s u : State w} (floor : 128 ≤ f) (stable : Stable s u) :
    image f u=image f s := by
  funext i
  unfold image
  apply stable.2.2
  unfold mapped slot
  split <;> omega

private theorem transportReady {w f pc : ℕ} {s u : State w} {o : NativeSharedBuildStep.Op}
    (stable : Stable s u) (ready : Ready f pc o s) : Ready f pc o u := by
  refine ⟨⟨ready.frame.1,ready.frame.2.1,?_⟩,ready.regs,ready.jumpFits,?_⟩
  · rw [stable.2.2 _ (by decide)];exact ready.frame.2.2
  · intro j hj
    rw [imageStable ready.frame.1 stable]
    exact ready.heaps j hj

private theorem transportSummary {w f pc : ℕ} {s u d : State w} {o : NativeSharedBuildStep.Op}
    (floor : 128 ≤ f) (stable : Stable s u) (out : Summary f pc o u d) : Summary f pc o s d := by
  have same := imageStable floor stable
  have aim : o.destination f u pc=o.destination f s pc := by cases o <;> simp [NativeSharedBuildStep.Op.destination,same]
  have changeAt : o.writes f u=o.writes f s := by cases o <;> simp [NativeSharedBuildStep.Op.writes,same]
  obtain ⟨dest,frame,mem,input,output,heap⟩:=out
  refine ⟨dest.trans aim,frame,?_,input.trans stable.1,output.trans stable.2.1,?_⟩
  · rw [same,changeAt] at mem
    exact mem
  · rw [changeAt] at heap
    intro i hi base notWritten
    exact (heap i hi base notWritten).trans (stable.2.2 i hi)

private theorem selectRun {w f pc : ℕ} (ops : List NativeSharedBuildStep.Op) (origin : ℕ)
    (o : NativeSharedBuildStep.Op) (s : State w)
    (lo : origin ≤ pc) (hi : pc < origin+ops.length) (key : ops[pc-origin]?=some o)
    (fits : 2*(origin+ops.length+1) < 2^w) (pr : (s.mem 8).toNat=pc) (ready : Ready f pc o s) :
    ∃ cost d,cost ≤ (select origin ops).size ∧ Exec (select origin ops) s cost d ∧ Summary f pc o s d := by
  induction ops generalizing origin s with
  | nil => simp at hi;omega
  | cons head more ih =>
    obtain ⟨a,u,aBound,pre,guard,pu,stable⟩:=compareRun (origin+1) pc s (by simp at fits;omega) (by omega) pr
    have readyU := transportReady stable ready
    by_cases first : pc=origin
    · have eq : o=head := by simpa [first] using key.symm
      subst head
      subst origin
      have choose : (u.mem 10).msb=true := by simp [guard]
      obtain ⟨b,d,bBound,run,p,fAt,mem,di,doo,heap⟩:=native_step_suspended_shared_build w f pc o u readyU
      have out : Summary f pc o u d := ⟨p,fAt,mem,di,doo,fun j low=>heap j (by omega)⟩
      exact ⟨a+(1+b),d,by simp [select,Block.size];omega,.seq pre (.yes choose run),
        transportSummary ready.frame.1 stable out⟩
    · have higher : origin+1 ≤ pc := by omega
      have endAt : pc < origin+1+more.length := by simp at hi;omega
      have index : more[pc-(origin+1)]?=some o := by
        rw [show pc-origin=(pc-(origin+1))+1 by omega] at key
        exact key
      have choose : (u.mem 10).msb=false := by simp [guard,not_lt_of_ge higher]
      obtain ⟨b,d,bBound,run,out⟩:=ih (origin+1) u higher endAt index (by simp at fits;omega) pu readyU
      exact ⟨a+(1+b+1),d,by simp [select,Block.size];omega,.seq pre (.no choose run),
        transportSummary ready.frame.1 stable out⟩

private theorem dispatchRun : NativeStaticBuildDispatch.Dispatch := by
  intro w f pc ops o s key fits fAt ready
  let u:=put s 8 (s.mem f)
  have init : Exec (.prim (.load 8 63)) s 1 u := .prim (by simp [Prim.eval,ready.frame.2.2,u])
  have beginAt : (u.mem 8).toNat=pc := (congrArg BitVec.toNat (atPut _ _ _)).trans fAt
  have stable : Stable s u := ⟨rfl,rfl,fun _ hi=>samePut _ _ _ _ (by omega)⟩
  have pcRange := List.getElem?_eq_some_iff.mp key
  obtain ⟨q,d,bound,ran,out⟩:=selectRun ops 0 o u (by omega) (by simpa using pcRange.1)
    (by simpa using key) (by simpa using fits) beginAt (transportReady stable ready)
  exact ⟨1+q,d,by simp [stepCode,Block.size];omega,.seq init ran,transportSummary ready.frame.1 stable out⟩

theorem solution : NativeStaticBuildDispatch.Spec := by
  exact ⟨fun _ p j s room large probe=>compareRun p j s room large probe,dispatchRun⟩
