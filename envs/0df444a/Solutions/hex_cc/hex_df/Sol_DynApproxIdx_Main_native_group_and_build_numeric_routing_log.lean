-- Prove2me | solution 1 for DynApproxIdx.Main.native_group_and_build_numeric_routing_log
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:34:35.082003+00:00
-- url     : https://prove2.me/submissions/4286ad13-f4f8-4c7f-ae47-5b2e0ae73cd3

import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeGroupWithRoutingLog
import Definitions.hex_8c.hex_15.Def_DynApproxIdx_Main_NativeGroupAndRouteNumericTags
import Theorems.hex_af.hex_ac.Thm_DynApproxIdx_Main_native_group_sorted_numeric_errata_tags
import Theorems.hex_0b.hex_eb.Thm_DynApproxIdx_Main_native_build_errata_routing_visit_log

open DynApproxIdx.Main DynApproxIdx.Main.NativeGroupAndRouteNumericTags DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.WeightedGroups (Item mass)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem addVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem+f.eval s.mem=a+b
  rw [l.1,r.1]

private theorem tagsMass (bs : List Item) :
    (NativeErrataBuckets.tags bs).length=mass bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    simp [NativeErrataBuckets.tags,mass] at ih ⊢

private theorem recordsLength (start : ℕ) (bs : List Item) :
    (NativeErrataBuckets.records start bs).length=3*bs.length := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨key,count⟩
    simp [NativeErrataBuckets.records,ih]
    omega

private theorem loadRouting {R dst queue node n : ℕ} (s : NatState)
    (bound : dst+3*n<R) (big : 3<R) (qb : queue<R) (nb : node<R) (dS : s.mem 40=dst) (qS : s.mem 41=queue)
    (nS : s.mem 42=node) (endS : s.mem 3=dst+3*n) :
    ∃ d,BEval R start s 4 d ∧ d.mem 3=dst ∧ d.mem 9=queue ∧ d.mem 11=n ∧ d.mem 12=node ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  let a:=s.put 11 n
  let b:=a.put 3 dst
  let c:=b.put 9 queue
  let d:=c.put 12 node
  have low := regVal (R:=R) s 40 dst (by decide) dS (by omega)
  have last := regVal (R:=R) s 3 (dst+3*n) (by decide) endS bound
  have count : val R s ((reg 3-reg 40)/3) n := by
    refine ⟨?_,⟨last.2,low.2⟩,big⟩
    change (s.mem 3-s.mem 40)/3=n
    rw [endS,dS,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left n (by decide)]
  have first : BEval R (.set 11 ((reg 3-reg 40)/3)) s 1 a := putValue count
  have second : BEval R (.set 3 (reg 40)) a 1 b := putValue (regVal a 40 dst (by decide) dS (by omega))
  have third : BEval R (.set 9 (reg 41)) b 1 c := putValue (regVal b 41 queue (by decide) qS qb)
  have fourth : BEval R (.set 12 (reg 42)) c 1 d := putValue (regVal c 42 node (by decide) nS nb)
  refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),
    by simp [d,c,b,NatState.put],by simp [d,c,NatState.put],by simp [d,c,b,a,NatState.put],
    by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j hj
  simp [d,c,b,a,NatState.put,Function.update_of_ne (by omega : j≠11),Function.update_of_ne (by omega : j≠3),
    Function.update_of_ne (by omega : j≠9),Function.update_of_ne (by omega : j≠12)]

theorem solution : NativeGroupWithRoutingLog.Spec := by
  constructor
  · intro σ g src dst queue node xs s sorted data bs
    obtain ⟨i,u,ib,groups,good,tagSeq,bLen,words,u3,ip,ot,preserve,lowRegs⟩:=native_group_sorted_numeric_errata_tags.1
      (cap σ) g src dst xs s sorted data.group
    let task:=NativeErrataRoutingBuild.rootTask bs node
    let R:=cap σ
    change bs.length ≤ xs.length at bLen
    have massEq : mass bs=xs.length := by rw [←tagsMass,tagSeq]
    have cursor : NativeErrataWeightSplit.prefixWeight src bs bs.length < R := by
      unfold NativeErrataWeightSplit.prefixWeight
      rw [List.take_length,massEq]
      exact data.group.sourceHigh
    have dlo:=data.group.destLow
    have dhi:=data.group.destHigh
    have qlo:=data.queueLow
    have qhi:=data.queueHigh
    have nlo:=data.nodeLow
    have nhi:=data.nodeHigh
    have bV : u.mem 40=dst := (lowRegs _ (by decide) (by decide)).trans data.bucketReg
    have qV : u.mem 41=queue := (lowRegs _ (by decide) (by decide)).trans data.queueReg
    have nV : u.mem 42=node := (lowRegs _ (by decide) (by decide)).trans data.nodeReg
    have bucketFit : dst+3*bs.length < R := by omega
    have nodeFit : node+8*bs.length+4<R := by unfold nodeWords at nhi;omega
    have queueFit : queue+(6*bs.length+9)<R := by unfold queueWords at qhi;omega
    obtain ⟨w,prep,w3,w9,w11,w12,wi,wo,keep⟩:=loadRouting u bucketFit (by omega) (by omega) (by omega) bV qV nV u3
    have tableNode := data.tableNode
    have tableQueue := data.tableQueue
    have nodeQueue := data.nodeQueue
    simp only [apart,bucketWords,queueWords,nodeWords] at tableNode tableQueue nodeQueue
    have each (b : Item) (mem : b∈bs) : b.1 < R ∧ 0 < b.2 := by
      have positive:=good.1 b mem
      refine ⟨data.group.values b.1 ?_,positive⟩
      rw [←tagSeq]
      exact List.mem_flatMap.mpr ⟨b,mem,by simp [Nat.ne_of_gt positive]⟩
    have fit : NativeErrataRoutingBuild.Safe R dst src queue bs task := by
      refine ⟨dlo,bucketFit,cursor,each,nlo,nodeFit,qlo,?_,?_,?_,?_⟩
      · change queue+3*(2*bs.length+1+2)<R;omega
      · change dst+3*bs.length ≤ node ∨ node+8*bs.length+4 ≤ dst;omega
      · change dst+3*bs.length ≤ queue ∨ queue+3*(2*bs.length+1+2) ≤ dst;omega
      · change node+8*bs.length+4 ≤ queue ∨ queue+3*(2*bs.length+1+2) ≤ node;omega
    have stored : wordsAt w.mem dst (NativeErrataBuckets.records src bs) := by
      intro j valid
      exact (keep _ (by omega)).trans (words j valid)
    obtain ⟨k,d,visit,kb,route,root,_,trace,count,allJobs,storedTrace,shapes,di,doo,frame⟩:=native_build_errata_routing_visit_log.1
      σ dst src queue node bs w fit stored w3 w9 w11 w12
    refine ⟨i+(4+k),d,visit,?_,.seq groups (.seq prep route),good,tagSeq,?_,root,trace,
      by simpa [NativeErrataRoutingBuild.slots,NativeErrataRoutingBuild.rootTask] using count,allJobs,storedTrace,shapes,
      di.trans (wi.trans ip),doo.trans (wo.trans ot),?_⟩
    · have rate : NativeErrataRoutingBuild.rate task ≤ 26+8*Nat.clog 2 (xs.length+1) := by
        have log := Nat.clog_mono_right 2 (Nat.add_le_add_right bLen 1)
        change 26+8*Nat.clog 2 (bs.length+1) ≤ _
        omega
      have slot : NativeErrataRoutingBuild.slots task ≤ 2*xs.length+1 := by change 2*bs.length+1≤_;omega
      have charge := Nat.mul_le_mul rate slot
      change k ≤ 5+NativeErrataRoutingBuild.rate task*NativeErrataRoutingBuild.slots task at kb
      unfold work
      omega
    · intro p within
      have used : p < 3*bs.length := by simpa only [recordsLength] using within
      have offNode : NativeErrataRoutingNode.outside node (8*bs.length+4) (dst+p) := by
        unfold NativeErrataRoutingNode.outside
        omega
      have offQueue : NativeErrataRoutingNode.outside queue (NativeErrataRoutingBuild.extent task) (dst+p) := by
        change dst+p < queue ∨ queue+3*(2*bs.length+1+2) ≤ dst+p
        omega
      exact (frame (dst+p) (by omega) offNode offQueue).trans (stored p within)
    · intro j low offDst offQueue offNode
      unfold bucketWords at offDst
      unfold queueWords at offQueue
      unfold nodeWords at offNode
      have nOutside : NativeErrataRoutingNode.outside node (8*bs.length+4) j := by unfold NativeErrataRoutingNode.outside;omega
      have qOutside : NativeErrataRoutingNode.outside queue (NativeErrataRoutingBuild.extent task) j := by
        change j < queue ∨ queue+3*(2*bs.length+1+2) ≤ j
        omega
      have bOutside : j < dst ∨ dst+3*bs.length ≤ j := by omega
      exact (frame j low nOutside qOutside).trans ((keep j low).trans (preserve j low bOutside))
  · have prep : start.room := by dsimp [start,cmds,Cmd.room,Expr.need];decide
    exact ⟨native_group_sorted_numeric_errata_tags.2,prep,native_build_errata_routing_visit_log.2⟩
