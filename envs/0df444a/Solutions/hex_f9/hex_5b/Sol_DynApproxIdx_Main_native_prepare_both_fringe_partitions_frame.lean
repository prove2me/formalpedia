-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_both_fringe_partitions_frame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:58:47.165365+00:00
-- url     : https://prove2.me/submissions/a9cfc0f1-ed82-450b-a190-8c152ecdc86e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_82.hex_a6.Def_DynApproxIdx_Main_NativeBothFringeSideFrame
import Theorems.hex_07.hex_9a.Thm_DynApproxIdx_Main_native_choose_joint_fringe_partition
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
import Theorems.hex_00.hex_d0.Thm_DynApproxIdx_Main_native_prepare_partition_from_serialized_arm_frame
import Theorems.hex_da.hex_82.Thm_DynApproxIdx_Main_native_switch_fringe_job_pointer
import Theorems.hex_5b.hex_7d.Thm_DynApproxIdx_Main_native_transport_sibling_fringe_plan
import Theorems.hex_f9.hex_80.Thm_DynApproxIdx_Main_native_transport_fringe_invocation
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeReadyPartitionInvocation NativeJointFringePartition NativeFringePhaseTransport
open NativePrepareBothFringeSides NativeFringeInvocationFrame NativeSubstringPassInput
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem prepLength (pc : ℕ) :
    pc+(NativePrepareSerializedSidePlan.code pc).length=NativePrepareSerializedSidePlan.endAt pc := by
  let a:=NativePartitionArmArguments.program.emit.size
  let b:=NativeSideRequestInput.program.emit.size
  let c:=NativePreparePartitionPlane.cursors.emit.size
  let d:=TemporarySideJournal.route.emit.size
  let e:=NativeMaterializedQuerySide.save.emit.size
  let f:=NativeReadSideBatch.advance.emit.size
  rw [NativePrepareSerializedSidePlan.code,List.length_append,blen,NativePreparePartitionPlane.code,List.length_append,blen,List.length_append,blen,
    NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,NativeMaterializedQuerySide.code,List.length_append,blen,
    TemporarySideJournal.lookupCode,List.length_append,blen]
  change pc+(a+(b+(c+(4+(d+12+e)+f+1))))=pc+a+b+c+4+d+12+e+f+1
  omega

private theorem keepLayoutCache {w : ℕ} (a : Config w) (b : Config w) (side flags N : ℕ) (temp : Cache)
    (low1:128 ≤ side) (low2:128 ≤ flags) (eq : ∀j,128 ≤ j → b.mem j=a.mem j)
    (good : cached a.mem side flags N temp) : cached b.mem side flags N temp := by
  intro i hi;exact copyCell _ (eq _ (by omega)) (eq _ (by omega)) (good i hi)

private theorem appendLog (m : ℕ→ℕ) (base : ℕ) (l r : List ℕ)
    (left : logAt base l m) (right : logAt (base+l.length) r m) : logAt base (l++r) m := by
  intro i hi
  by_cases small:i<l.length
  · rw [List.getElem_append_left small];exact left i small
  · rw [List.getElem_append_right (by omega),show base+i=(base+l.length)+(i-l.length) by omega]
    exact right _ (by simp at hi;omega)

private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

theorem solution : NativePrepareBothFringeSides.FrameSpec := by
  intro σ w N base top pc a p perm temp P ω c arg here entry
  let first:=visit p perm ω (ids a.left) temp c.coinPos
  let last:=visit p perm ω (ids a.right) first.cache first.coins
  let v:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  let b:=Joint a p perm temp ω c.coinPos
  have ⟨layout,leftPlan,rightPlan,joint,expectL,expectR,expectL'⟩:=
    native_choose_joint_fringe_partition (cap σ) w N top a p perm temp ω c.coinPos (TemporarySideJournal.observe c) arg.joint
      arg.leftBounds.separate arg.rightBounds.separate arg.leftReady arg.rightReady
  change b.layout (cap σ) at layout
  have comp : v=⟨last.cache,last.coins,first.log++last.log⟩ :=
    (native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left)).1 (ids a.right)
  have both:=layout
  obtain ⟨sameH,inst,mode,radix,oldTop,table,oldLast,vocab,dst,width,side,fit,reserve,space,hcap,sep,sw,sb,sl,sr⟩:=both
  have heaps:=arg.heaps
  obtain ⟨flo,ps,pf,qs,qf,bc⟩:=heaps
  have nL : (ids a.left).length=a.left.job.n := List.length_map ..
  have nR : (ids a.right).length=a.right.job.n := List.length_map ..
  have logL : first.log.length ≤ 2*a.left.job.n := by rw [←nL];exact (native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left)).2.2.2.1
  have logR : last.log.length ≤ 2*a.right.job.n := by rw [←nR];exact (native_compose_query_side_visits w p perm first.cache ω first.coins (ids a.right)).2.2.2.1
  have ordL := arg.topCap
  have topFloor := arg.topFloor
  have rightPC := afterAt (A:=NativePrepareSerializedSidePlan.code pc)
    (B:=((NativeFringeArmPointer.move false).emit.code (moveAt pc) ++
      (NativePrepareSerializedSidePlan.code (NativePrepareBothFringeSides.rightAt pc) ++ (NativeFringeArmPointer.move true).emit.code (backAt pc)))) here
  rw [prepLength] at rightPC
  change At P (moveAt pc) _ at rightPC
  have rightPrep := afterAt (A:=(NativeFringeArmPointer.move false).emit.code (moveAt pc))
    (B:=NativePrepareSerializedSidePlan.code (NativePrepareBothFringeSides.rightAt pc) ++ (NativeFringeArmPointer.move true).emit.code (backAt pc)) rightPC
  rw [blen] at rightPrep
  change At P (NativePrepareBothFringeSides.rightAt pc) _ at rightPrep
  have backCode := afterAt (A:=NativePrepareSerializedSidePlan.code (NativePrepareBothFringeSides.rightAt pc))
    (B:=(NativeFringeArmPointer.move true).emit.code (backAt pc)) rightPrep
  rw [prepLength] at backCode
  change At P (backAt pc) _ at backCode
  have realL : b.left.ready (cap σ) (hypothetical b.left (TemporarySideJournal.observe c)) := leftPlan
  obtain ⟨n1,nt,point,post,coins,PL,TL,newTop,log,li,lo,frame1,regs1,act1,peak1⟩:=
    native_prepare_partition_from_serialized_arm_frame σ w N base top pc b.left p perm temp P ω c arg.positive arg.sideWidth
      arg.radix arg.heaps arg.leftBounds.separate realL (fun j h=>⟨arg.leftBounds.idsSmall j h,arg.leftBounds.binary j h⟩)
      (fun j h=>expectL j.1 (List.mem_map.mpr ⟨j,h,rfl⟩)) arg.topFloor (by change top+2*a.left.job.n<cap σ;omega)
      arg.leftBounds.sideCap arg.leftBounds.packetCap arg.leftBounds.signFits arg.r40 arg.r41 arg.r42 arg.r43 arg.r60
      (leftAt here) entry arg.persistent arg.temporary
  let c1:=run P ω c n1
  have ready0:=rightPlan
  have rightFit : b.left.instruction+8 < cap σ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hf,_⟩:=ready0
    change b.right.instruction+8<cap σ at hf
    omega
  have post2:=post
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ptr,_⟩:=post2
  obtain ⟨n2,n2t,point2,new62,moved,i2,o2,act2,peak2⟩:=
    native_switch_fringe_job_pointer σ w b.left.instruction (moveAt pc) false P ω c1 rightFit
      (arg.pointerWidth false) ptr (leftAt rightPC) point
  let c2:=run P ω c1 n2
  have c2in : (c2.mem 62).toNat=b.right.instruction := new62.trans inst.symm
  have movedHigh (i : ℕ) (low:128 ≤ i) := moved i (.inr low) (by omega)
  have preserved (i : ℕ) (tiny:i<64) (other:i∉NativePrepareSerializedSidePlan.lowScratch) (ne:i≠62) : c2.mem i=c.mem i :=
    (moved i (.inl tiny) ne).trans (regs1 _ tiny other)
  have c263 : c2.mem 63=c.mem 63 := preserved _ (by decide) (by decide) (by decide)
  have c2coin : c2.coinPos=first.coins := (peak2 n2 le_rfl).1.trans coins
  have c2Top : (c2.mem 60).toNat=top+first.log.length := (congrArg BitVec.toNat (moved 60 (.inl (by decide)) (by decide))).trans newTop
  have footprint2 (i : ℕ) (low:128 ≤ i) (rg:i < b.left.job.plan.dst ∨ b.left.job.plan.dst+3*b.left.job.n ≤ i)
      (arena:∀j∈ids b.left,i≠b.left.job.plan.sideBase+j) (gap:i < top ∨ top+first.log.length ≤ i) (no:i∉first.log) : c2.mem i=c.mem i :=
    (movedHigh i low).trans (frame1 i low rg arena gap no)
  have rightReady := native_transport_sibling_fringe_plan (cap σ) w N top b.left b.right p perm temp ω c c2
    arg.leftClear arg.leftBounds.sideCap arg.rightBounds.separate (by have :=post.1.2.2.1;omega)
    (fun j hj=>by obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hj;exact arg.leftBounds.idsSmall _ hx)
    rightPlan footprint2 c2in c263
  have leftBit : ∀j∈b.left.job.plan.items,(c1.mem (b.left.job.plan.sideBase+j.1)).toNat=flag b.left.job.side j.1 := by
    have old:=post
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩:=old
    intro j h
    exact (p j h).2
  have sourceRanges (i : ℕ) (h:i∈first.log) : p.querySide ≤ i ∧ i < base := by
    have loc:=(native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left)).2.2.2.2 i h
    obtain ⟨j,hj,atJ⟩:=loc
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hj
    have boundJ := arg.leftBounds.idsSmall x hx
    rcases atJ with rfl|rfl <;> omega
  have lsb := arg.leftBounds.separate
  have sbLow : 128 ≤ b.left.job.plan.sideBase := by
    have g:=post.1
    exact g.2.2.1
  have shared : b.left.job.plan.sideBase=b.right.job.plan.sideBase := side.symm
  have endSide : b.left.job.plan.sideBase+N ≤ b.left.job.plan.dst := arg.leftBounds.sideCap
  have loCache : b.left.job.plan.dst ≤ p.persistentSide := by
    have hc:=arg.leftBounds.packetCap
    change b.left.job.plan.dst+3*b.left.job.n ≤ p.persistentSide at hc
    omega
  have rightBinary (j : Packet) (h:j∈b.right.job.plan.items) : (c2.mem (b.right.job.plan.sideBase+j.1)).toNat ≤ 1 := by
    have jt:=arg.rightBounds.idsSmall j h
    by_cases read:j.1∈ids b.left
    · obtain ⟨x,hx,xe⟩:=List.mem_map.mp read
      have xeq : x.1=j.1 := xe
      have eq := congrArg BitVec.toNat (movedHigh (b.right.job.plan.sideBase+j.1) (by omega))
      rw [eq,←shared,←xeq,leftBit x hx];cases bit:b.left.job.side x.1 <;> simp [NativeSubstringPassInput.flag,bit]
    · have eq := footprint2 (b.right.job.plan.sideBase+j.1) (by omega) (.inl (by omega))
        (fun i hi eq=>read (by
          have same : j.1=i := by omega
          simpa only [same] using hi))
        (.inl (by omega)) (fun h=>by have :=(sourceRanges _ h).1;omega)
      rw [eq];exact arg.rightBounds.binary j h
  have postBounds := arg.rightBounds.separate
  have extendRight : Disjoint b.right p N (top+first.log.length) := by
    unfold NativeReadyPartitionInvocation.Disjoint at postBounds ⊢
    obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩:=postBounds
    exact ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,by omega⟩
  have expR (j : Packet) (h:j∈b.right.job.plan.items) :
      (perm j.1).or ((visit p perm ω (ids b.right) first.cache c2.coinPos).cache j.1)=some (b.right.job.side j.1) := by
    rw [c2coin]
    exact expectR _ (List.mem_map.mpr ⟨j,h,rfl⟩)
  have readReg (i : ℕ) (tiny:i<64) (other:i∉NativePrepareSerializedSidePlan.lowScratch) (ne:i≠62) :=
    congrArg BitVec.toNat (preserved i tiny other ne)
  have capR : top+first.log.length+2*b.right.job.n < cap σ := by change top+first.log.length+2*a.right.job.n<cap σ;omega
  obtain ⟨n3,n3t,point3,postR,coinR,perR,tempR,topR,logR',i3,o3,frame3,regs3,act3,peak3⟩:=
    native_prepare_partition_from_serialized_arm_frame σ w N base (top+first.log.length) (NativePrepareBothFringeSides.rightAt pc)
      b.right p perm first.cache P ω c2 arg.positive arg.sideWidth arg.radix arg.heaps extendRight rightReady
      (fun j h=>⟨arg.rightBounds.idsSmall j h,rightBinary j h⟩) expR (by omega) capR
      arg.rightBounds.sideCap arg.rightBounds.packetCap arg.rightBounds.signFits
      ((readReg 40 (by decide) (by decide) (by decide)).trans arg.r40) ((readReg 41 (by decide) (by decide) (by decide)).trans arg.r41)
      ((readReg 42 (by decide) (by decide) (by decide)).trans arg.r42) ((readReg 43 (by decide) (by decide) (by decide)).trans arg.r43)
      c2Top (leftAt rightPrep) point2
      (keepLayoutCache _ _ _ _ _ _ flo (by omega) movedHigh PL)
      (keepLayoutCache _ _ _ _ _ _ (by omega) (by omega) movedHigh TL)
  rw [c2coin] at coinR tempR topR logR' frame3
  let c3:=run P ω c2 n3
  have after3:=postR
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,right62,_⟩:=after3
  have rollbackPtr : (c3.mem 62).toNat=NativeFringeArmPointer.src true b.left.instruction := right62.trans inst
  obtain ⟨n4,n4t,point4,final62,moved4,i4,o4,act4,peak4⟩:=
    native_switch_fringe_job_pointer σ w b.left.instruction (backAt pc) true P ω c3 rightFit (arg.pointerWidth true) rollbackPtr backCode point3
  let d:=run P ω c3 n4
  have endKeep (i : ℕ) (low:128 ≤ i) := moved4 i (.inr low) (by omega)
  have end63 : d.mem 63=c1.mem 63 :=
    (moved4 63 (.inl (by decide)) (by decide)).trans ((regs3 63 (by decide) (by decide)).trans (moved 63 (.inl (by decide)) (by decide)))
  have origEq63 : d.mem 63=c3.mem 63 := moved4 63 (.inl (by decide)) (by decide)
  have logRng (i : ℕ) (h:i∈last.log) : p.querySide ≤ i ∧ i < base := by
    obtain ⟨j,hj,eq⟩:=(native_compose_query_side_visits w p perm first.cache ω first.coins (ids a.right)).2.2.2.2 i h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hj
    have small:=arg.rightBounds.idsSmall x hx
    rcases eq with rfl|rfl <;> omega
  have prior (i : ℕ) (lo:128 ≤ i) (gap:i < b.right.job.plan.dst ∨ b.right.job.plan.dst+3*b.right.job.n ≤ i)
      (skip:∀j∈ids b.right,i≠b.right.job.plan.sideBase+j)
      (jr:i < top+first.log.length ∨ top+first.log.length+last.log.length ≤ i) (no:i∉last.log) : d.mem i=c1.mem i :=
    (endKeep i lo).trans ((frame3 i lo gap skip jr no).trans (movedHigh i lo))
  have rightBit : ∀j∈b.right.job.plan.items,(c3.mem (b.right.job.plan.sideBase+j.1)).toNat=flag b.right.job.side j.1 := by
    have old:=postR
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩:=old
    intro j h
    exact (p j h).2
  have sharedBit (i : ℕ) : b.left.job.side i=b.right.job.side i := rfl
  have finalLeftBit (x : Packet) (hit:x∈b.left.job.plan.items) : (d.mem (b.left.job.plan.sideBase+x.1)).toNat=flag b.left.job.side x.1 := by
    have xfit :=arg.leftBounds.idsSmall x hit
    by_cases overlap:x.1∈ids b.right
    · obtain ⟨y,hy,eq⟩:=List.mem_map.mp overlap
      rw [shared,←eq]
      change (d.mem (b.right.job.plan.sideBase+y.1)).toNat=flag b.right.job.side y.1
      exact (congrArg BitVec.toNat (endKeep _ (by omega))).trans (rightBit y hy)
    · have eq := prior (b.left.job.plan.sideBase+x.1) (by omega) (.inl (by omega))
        (fun j hj eq=>overlap (by
          have same : x.1=j := by omega
          simpa only [same] using hj))
        (.inl (by omega)) (fun h=>by have :=(logRng _ h).1;omega)
      rw [eq];exact leftBit x hit
  have keepLeftReads (i : ℕ) (used:footprint b.left i) : (TemporarySideJournal.observe d).mem i=(TemporarySideJournal.observe c1).mem i := by
    have ds:=arg.leftBounds.separate
    change NativeReadyPartitionInvocation.Disjoint b.left p N top at ds
    obtain ⟨heap,wp,leftP,rightP,sd,hd,td,hq,tq,qs0,qf0⟩:=ds
    have rclear:=arg.rightClear
    change Clear b.right b.left p at rclear
    obtain ⟨l1,l2,l3,l4⟩:=rclear
    have good:=post.1
    obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good
    have ready1:=post
    obtain ⟨_,_,_,_,_,_,_,_,tl,hl,_,il,_,_,_,_,_,_,_,_⟩:=ready1
    unfold footprint Within at used
    rcases used with h|h|h|h|h|h
    all_goals exact congrArg BitVec.toNat (prior i (by omega) (by omega) (fun j hj=>by
        have jfit : j<N := by obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hj;exact arg.rightBounds.idsSmall _ hy
        omega) (.inl (by omega)) (fun hn=>by have :=(logRng _ hn).1;omega))
  have leftReady := native_transport_fringe_invocation (cap σ) b.left (TemporarySideJournal.observe c1) (TemporarySideJournal.observe d)
    post (final62.trans ptr.symm) (congrArg BitVec.toNat end63) keepLeftReads finalLeftBit
  have endR : b.right.ready (cap σ) ((TemporarySideJournal.observe d).put 62 b.right.instruction) := by
    apply native_transport_fringe_invocation (cap σ) b.right (TemporarySideJournal.observe c3) _ postR
    · simpa [NatState.put] using right62.symm
    · simpa [NatState.put,TemporarySideJournal.observe] using congrArg BitVec.toNat origEq63
    · intro i used
      have highMin : 128 ≤ i := by
        have ready3:=postR
        obtain ⟨good,_,_,_,_,_,_,_,tl,hl,_,il,_⟩:=ready3
        obtain ⟨wl,_,_,_,lb,_,rb,_⟩:=good
        unfold footprint Within at used;rcases used with h|h|h|h|h|h <;> omega
      simp only [NatState.put,Function.update_of_ne (by omega : i≠62)]
      exact congrArg BitVec.toNat (endKeep i highMin)
    · intro j hit
      have highMin : 128 ≤ b.right.job.plan.sideBase+j.1 := by omega
      simp only [NatState.put,Function.update_of_ne (by omega : b.right.job.plan.sideBase+j.1≠62)]
      exact (congrArg BitVec.toNat (endKeep _ highMin)).trans (rightBit _ hit)
  have packetEndR:=arg.rightBounds.packetCap
  change b.right.job.plan.dst+3*b.right.job.n ≤ p.persistentSide at packetEndR
  have logAll : logAt top (first.log++last.log) (TemporarySideJournal.observe d).mem := by
    apply appendLog
    · intro i hi
      have eq := prior (top+i) (by omega) (.inr (by omega)) (fun j hj=>by
        have jn : j<N := by obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hj;exact arg.rightBounds.idsSmall _ hy
        omega) (.inl (by omega)) (fun h=>by have :=(logRng _ h).2;omega)
      exact (congrArg BitVec.toNat eq).trans (log i hi)
    · intro i hi
      exact (congrArg BitVec.toNat (endKeep _ (by omega))).trans (logR' i hi)
  have tr : run P ω c (n1+n2+n3+n4)=d := by
    rw [splitTime P ω c (n1+n2+n3) n4,splitTime P ω c (n1+n2) n3,splitTime P ω c n1 n2]
  have progress1 : Progress P ω c n1 (7*a.left.job.n) := ⟨act1,peak1⟩
  have progress2 : Progress P ω c1 n2 0 := by
    refine ⟨act2,?_⟩;intro j hj
    have emb : (↑j:ℕ∞) ≤ ↑n2 := by exact_mod_cast hj
    simpa using ((peak2 j hj).2.trans (add_le_add le_rfl emb))
  have progress3 : Progress P ω c2 n3 (7*a.right.job.n) := ⟨act3,peak3⟩
  have progress4 : Progress P ω c3 n4 0 := by
    refine ⟨act4,?_⟩;intro j hj
    have emb : (↑j:ℕ∞) ≤ ↑n4 := by exact_mod_cast hj
    simpa using ((peak4 j hj).2.trans (add_le_add le_rfl emb))
  have prog12:=join P ω c n1 n2 _ _ progress1 progress2
  have prog123:=join P ω c (n1+n2) n3 _ _ prog12 (by rwa [splitTime P ω c n1 n2])
  have finalProgress:=join P ω c (n1+n2+n3) n4 _ _ prog123
    (by rwa [splitTime P ω c (n1+n2) n3,splitTime P ω c n1 n2])
  have nt' : n1 ≤ NativePrepareSerializedSidePlan.cost a.left.job.n := nt
  have n3' : n3 ≤ NativePrepareSerializedSidePlan.cost a.right.job.n := n3t
  refine ⟨n1+n2+n3+n4,by unfold cost;omega,?_⟩
  dsimp only
  rw [tr]
  change d.pc=endAt pc ∧ b.ready (cap σ) _ ∧ b.left.partition=b.right.partition ∧ d.coinPos=v.coins ∧ _
  have coinV : d.coinPos=v.coins := by rw [comp];exact (peak4 n4 le_rfl).1.trans coinR
  have cacheV : cached d.mem p.querySide p.queryFlag N v.cache := by
    rw [comp];exact keepLayoutCache _ _ _ _ _ _ (by omega) (by omega) endKeep tempR
  have logV : logAt top v.log (TemporarySideJournal.observe d).mem := by rw [comp];exact logAll
  have endV : (d.mem 60).toNat=top+v.log.length := by
    have eq := congrArg BitVec.toNat (moved4 60 (.inl (by decide)) (by decide))
    rw [eq,topR,comp]
    change top+first.log.length+last.log.length=top+(first.log++last.log).length
    simp [Nat.add_assoc]
  refine ⟨point4,⟨layout,leftReady,endR⟩,joint,coinV,
    keepLayoutCache _ _ _ _ _ _ flo (by omega) endKeep perR,cacheV,endV,logV,
    i4.trans (i3.trans (i2.trans li)),o4.trans (o3.trans (o2.trans lo)),?_,?_,finalProgress.1,?_⟩
  · intro i low outside noWrite gap noLog
    have gg : i < top ∨ top+(first.log++last.log).length ≤ i := by
      change i < top ∨ top+v.log.length ≤ i at gap
      rwa [comp] at gap
    have no : i∉first.log++last.log := by change i∉v.log at noLog;rwa [comp] at noLog
    rw [List.length_append] at gg
    have a1 : i < b.left.job.plan.dst ∨ b.left.job.plan.dst+3*b.left.job.n ≤ i := by
      change i < b.left.job.plan.dst ∨ b.left.job.plan.dst+3*(b.left.job.n+b.right.job.n) ≤ i at outside
      omega
    have a2 : i < b.right.job.plan.dst ∨ b.right.job.plan.dst+3*b.right.job.n ≤ i := by
      change i < b.left.job.plan.dst ∨ b.left.job.plan.dst+3*(b.left.job.n+b.right.job.n) ≤ i at outside
      omega
    have b1 (j : ℕ) (hj:j∈ids b.left) := noWrite j (List.mem_append_left _ hj)
    have b2 (j : ℕ) (hj:j∈ids b.right) : i≠b.right.job.plan.sideBase+j := by
      rw [←shared];exact noWrite j (List.mem_append_right _ hj)
    have leftGap : i < top ∨ top+first.log.length ≤ i := by omega
    exact (prior i low a2 b2 (by omega) (fun h=>no (List.mem_append_right _ h))).trans
      (frame1 i low a1 b1 leftGap (fun h=>no (List.mem_append_left _ h)))
  · intro i tiny nr quiet
    exact (moved4 i (.inl tiny) nr).trans ((regs3 i tiny quiet).trans (preserved i tiny quiet nr))
  · simpa [Nat.mul_add] using finalProgress.2
