-- Prove2me | solution 1 for DynApproxIdx.Main.native_evaluate_frozen_anchor_ordinal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:37:01.234697+00:00
-- url     : https://prove2.me/submissions/a4e9a620-2809-482e-a793-a035987da2d3

import Definitions.hex_94.hex_39.Def_DynApproxIdx_Main_NativeFrozenOrdinalEvaluation
import Theorems.hex_b1.hex_a2.Thm_DynApproxIdx_Main_native_measured_anchor_lookup

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredAnchorRAMLookup
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeReadFrozenOrdinal (readFields locator)

private def Frame (s t : NatState) := s.input=t.input ∧ s.output=t.output ∧ ∀ i,i≠50 → i≠51 → i≠52 → t.mem i=s.mem i
private theorem reflex (s : NatState) : Frame s s := ⟨rfl,rfl,by simp⟩
private theorem frame_trans {s t u : NatState} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,fun i h j k=>(b.2.2 i h j k).trans (a.2.2 i h j k)⟩
private theorem wrote (s : NatState) (x v : ℕ) (loc : x=50 ∨ x=51 ∨ x=52) : Frame s (s.put x v) := by
  refine ⟨rfl,rfl,?_⟩;intro i n a b
  simp [NatState.put,Function.update_of_ne (by omega : i≠x)]
private theorem high {s t : NatState} (frame : Frame s t) {i : ℕ} (big : 128 ≤ i) : t.mem i=s.mem i := frame.2.2 i (by omega) (by omega) (by omega)

private theorem head {R m p} (t : Tree) (g : stored R m p t) :
    128 ≤ p ∧ p+8<R ∧ ∀ a,m (p+5+a.field)=weight a t ∧ weight a t<R := by cases t <;> exact g.1

private theorem transfer (R : ℕ) (m m' : ℕ→ℕ) (t : Tree) (p : ℕ) (g : stored R m p t)
    (eq : ∀ i,128 ≤ i → m' i=m i) : stored R m' p t := by
  induction t generalizing p with
  | leaf a=>
    obtain ⟨⟨lo,cap,total⟩,tag,fst,snd,below,below'⟩:=g
    refine ⟨⟨lo,cap,?_⟩,?_,?_,?_,below,below'⟩
    · intro axis;rw [eq _ (by omega)];exact total axis
    · rw [eq _ lo,tag]
    · rw [eq _ (by omega),fst]
    · rw [eq _ (by omega),snd]
  | fork a b ia ib=>
    obtain ⟨⟨lo,cap,total⟩,tag,parts,l,r⟩:=g
    refine ⟨⟨lo,cap,?_⟩,?_,?_,?_,?_⟩
    · intro axis;rw [eq _ (by omega)];exact total axis
    · rw [eq _ lo,tag]
    · intro axis;rw [eq _ (by omega),parts]
    · rw [eq _ (by omega)];exact ia _ l
    · rw [eq _ (by omega)];exact ib _ r

private theorem read_field (s : NatState) {d R p val : ℕ} (pr : s.mem 50=p) (big : 128 ≤ p) (pf : p<R)
    (off : d<R) (value : s.mem (p+d)=val) (below : val<R) :
    (field d).small R s.mem ∧ (field d).eval s.mem=val := by
  simp [field,Expr.small,Expr.eval,Op.nat,Outside,pr,value];omega

private theorem setting {s : NatState} {r R v : ℕ} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set fit
private theorem field_bounded (a : Axis) : a.field ≤ 3 := by cases a <;> decide

private theorem traverse (axis tally : Axis) (R : ℕ) (t : Tree) (s : NatState) (p q off : ℕ) (heap : stored R s.mem p t)
    (pt : s.mem 50=p) (key : s.mem 51=q) (base : s.mem 52=off) (qfit : q<R) (fit : off+weight tally t<R) :
    let target:=choose axis tally off q t
    ∃ n out, BEval R (path axis tally) s n out ∧ n ≤ 5*height t+1 ∧ Frame s out ∧
      out.mem 51=target.residual ∧ out.mem 52=target.skipped ∧
      stored R out.mem (out.mem 50) (.leaf target.item) := by
  induction t generalizing s p q off with
  | leaf item=>
    have bounds:=head _ heap
    have tag : s.mem (p+0)=0 := by simpa using heap.2.1
    have z:=read_field (R:=R) s pt bounds.1 (by omega) (by omega) tag (by omega)
    have stop : BEval R (path axis tally) s 1 s := .stop ⟨by change 0<R;omega,z.1⟩ (by change (field 0).eval s.mem ≤ 0;rw [z.2])
    exact ⟨_,s,stop,by simp [height],reflex _,key,base,by simpa only [pt,choose] using heap⟩
  | fork a b ia ib=>
    have H:=head _ heap
    obtain ⟨_,tag,props,ls,rs⟩:=heap
    have L:=head a ls
    have right:=head b rs
    have look:=read_field (R:=R) s pt H.1 (by omega) (by omega) (show s.mem (p+0)=1 by simpa using tag) (by omega)
    have leftVal (t : Axis) :=read_field (R:=R) s pt H.1 (by omega) (by have:=field_bounded t;omega) (props t) (L.2.2 t).2
    have kc : (reg 51).small R s.mem := by simp [Expr.small,Outside,key,qfit]
    have loopTest : (Expr.lit 0).small R s.mem ∧ (field 0).small R s.mem := ⟨by change 0<R;omega,look.1⟩
    have loopTrue : (Expr.lit 0).eval s.mem < (field 0).eval s.mem := by change 0<(field 0).eval s.mem;rw [look.2];decide
    have checked : (reg 51).small R s.mem ∧ (field axis.field).small R s.mem := ⟨kc,(leftVal axis).1⟩
    change off+(weight tally a+weight tally b)<R at fit
    by_cases hit : q<weight axis a
    · let u:=s.put 50 (s.mem (p+4))
      have frame:=wrote s 50 (s.mem (p+4)) (by simp)
      have ptr:=read_field (R:=R) s pt H.1 (by omega) (by omega) (show s.mem (p+4)=_ from rfl) (by omega : s.mem (p+4)<R)
      have descend : BEval R leftChild s 1 u := setting ptr.1 ptr.2
      have lt : (reg 51).eval s.mem < (field axis.field).eval s.mem := by rw [(leftVal axis).2];simpa [Expr.eval,key] using hit
      obtain ⟨n,out,trace,cost,safe,qend,offend,leaf⟩:=ia u (s.mem (p+4)) q off
        (transfer R s.mem u.mem a _ ls (fun i hi=>high frame hi)) (by simp [u,NatState.put])
        (by simp [u,NatState.put,key]) (by simp [u,NatState.put,base]) qfit (by omega)
      have doRun : BEval R (path axis tally) s (1+(1+1)+n) out := .more loopTest loopTrue (.yes checked lt descend) trace
      simp only [choose,if_pos hit]
      exact ⟨_,out,doRun,by simp [height];omega,frame_trans frame safe,qend,offend,leaf⟩
    · let u:=s.put 51 (q-weight axis a)
      let v:=u.put 52 (off+weight tally a)
      let w:=v.put 50 (s.mem (p+5))
      have fu:=wrote s 51 (q-weight axis a) (by simp)
      have fv:=wrote u 52 (off+weight tally a) (by simp)
      have fw:=wrote v 50 (s.mem (p+5)) (by simp)
      have f:=frame_trans (frame_trans fu fv) fw
      have cut : BEval R (.set 51 (reg 51-field axis.field)) s 1 u := setting ⟨kc,(leftVal axis).1⟩
        (by change s.mem 51-(field axis.field).eval s.mem=q-weight axis a;rw [key,(leftVal axis).2])
      have up : u.mem 50=p := by simp [u,NatState.put,pt]
      have vu : u.mem 52=off := by simp [u,NatState.put,base]
      have cache := read_field (R:=R) u up H.1 (by omega) (by have:=field_bounded tally;omega)
        ((high fu (by omega : 128 ≤ p+tally.field)).trans (props tally)) (L.2.2 tally).2
      have tallyStep : BEval R (.set 52 (reg 52+field tally.field)) u 1 v := setting
        ⟨by simp [Expr.small,Outside,vu];omega,cache.1⟩ (by change u.mem 52+(field tally.field).eval u.mem=_;rw [vu,cache.2])
      have vp : v.mem 50=p := by simp [v,u,NatState.put,pt]
      have next:=read_field (R:=R) v vp H.1 (by omega) (by omega) (high (frame_trans fu fv) (by omega : 128 ≤ p+5)) (by omega : s.mem (p+5)<R)
      have move : BEval R (.set 50 (field 5)) v 1 w := setting next.1 next.2
      have ge : (field axis.field).eval s.mem  ≤  (reg 51).eval s.mem := by rw [(leftVal axis).2];change _ ≤ s.mem 51;omega
      obtain ⟨n,out,trace,cost,safe,qend,offend,leaf⟩:=ib w (s.mem (p+5)) (q-weight axis a) (off+weight tally a)
        (transfer R s.mem w.mem b _ rs (fun i hi=>high f hi)) (by simp [w,NatState.put])
        (by simp [w,v,u,NatState.put]) (by simp [w,v,NatState.put]) (by omega) (by omega)
      have doRun : BEval R (path axis tally) s (1+(1+(1+(1+1)))+n) out :=
        .more loopTest loopTrue (.no checked ge (.seq cut (.seq tallyStep move))) trace
      simp only [choose,if_neg hit]
      exact ⟨_,out,doRun,by simp [height];omega,frame_trans f safe,qend,offend,leaf⟩

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩
private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small
private theorem smallLoad {R p offset value : ℕ} {s : NatState} (pAt : s.mem 50=p) (lo : 128 ≤ p)
    (hi : p+offset<R) (hit : s.mem (p+offset)=value) (valueFit : value<R) :
    (.load (reg 50+Expr.lit offset) : Expr).small R s.mem ∧
    (.load (reg 50+Expr.lit offset) : Expr).eval s.mem=value := by
  have addr : (reg 50+Expr.lit offset).eval s.mem=p+offset := by change s.mem 50+offset=p+offset;rw [pAt]
  refine ⟨⟨⟨onReg (by decide) (by omega) pAt,by change offset<R;omega⟩,?_,?_⟩,?_⟩
  · rw [addr];exact .inr (by omega)
  · change s.mem ((reg 50+Expr.lit offset).eval s.mem)<R
    rw [addr,hit];exact valueFit
  · change s.mem ((reg 50+Expr.lit offset).eval s.mem)=_
    rw [addr,hit]
private theorem picked (t : MeasuredAnchorRAMLookup.Tree) (off q : ℕ) :
    (choose .rows .letters off q t).item∈MeasuredAnchorRAMLookup.contents t := by
  induction t generalizing off q with
  | leaf x=>simp [choose,MeasuredAnchorRAMLookup.contents]
  | fork a b ihA ihB=>
    unfold choose MeasuredAnchorRAMLookup.contents
    apply List.mem_append.mpr
    split
    · exact .inl (ihA _ _)
    · exact .inr (ihB _ _)

private theorem allPayload (t : FrozenAnchorCoordinates.Node) (x : MeasuredAnchorRAMLookup.Payload)
    (hx : x∈MeasuredAnchorRAMLookup.contents (encode gapPayload t)) :
    x.first=x.letters ∧ x.second=x.live ∧ x.live≤1 := by
  induction t with
  | leaf g _ =>
    have eq : x=gapPayload g := by simpa [encode,MeasuredAnchorRAMLookup.contents] using hx
    subst x
    cases he : g.alive <;> simp [gapPayload,he]
  | two _ _ _ a b ia ib =>
    simp only [encode,MeasuredAnchorRAMLookup.contents,List.mem_append] at hx
    exact hx.elim ia ib
  | three _ _ _ a b c ia ib ic =>
    simp only [encode,MeasuredAnchorRAMLookup.contents,List.mem_append] at hx
    exact hx.elim ia (Or.elim · ib ic)


private theorem coordinateBound (t : Tree) (off q : ℕ) :
    let a:=choose .rows .letters off q t
    a.skipped+a.item.letters ≤ off+weight .letters t := by
  induction t generalizing off q with
  | leaf => simp [choose,weight]
  | fork a b ihA ihB =>
    simp only [choose,weight]
    split
    · exact (ihA _ _).trans (by omega)
    · have h:=ihB (off+weight .letters a) (q-weight .rows a)
      omega

theorem solution : NativeFrozenOrdinalEvaluation.Spec := by
  constructor
  · intro R h root rank node s good initial rootAt rankAt rankFit
    let t:=encode gapPayload node
    let target:=choose .rows .letters 0 rank t
    let u:=s.put 52 0
    have fu:=wrote s 52 0 (by simp)
    have rootBounds:=head t initial
    have heap := transfer R s.mem u.mem t root initial (fun i hi=>high fu hi)
    obtain ⟨a,v,route,rate,frame,remaining,skipped,leaf⟩:=traverse .rows .letters R t u root rank 0 heap
      (by simp [u,NatState.put,rootAt]) (by simp [u,NatState.put,rankAt]) (by simp [u,NatState.put]) rankFit
      (by simpa using (rootBounds.2.2 .letters).2)
    have f:=frame_trans fu frame
    have loc : BEval R locator s (1+a) v :=
      .seq (show BEval R (.set 52 0) s 1 u from .set (by change 0<R;omega)) route
    obtain ⟨⟨floor,leafFit,_⟩,_,firstWord,secondWord,firstFit,secondFit⟩:=leaf
    have equal := ((native_measured_anchor_lookup .rows .letters).2.2.2 h node good).2 0 rank
    have ht := ((native_measured_anchor_lookup .rows .letters).2.2.2 h node good).1
    have equals := allPayload node target.item (picked t 0 rank)
    have posFit : target.skipped+target.item.first < R := by
      rw [equals.1]
      exact (by simpa only [target,Nat.zero_add] using coordinateBound t 0 rank :
        target.skipped+target.item.letters ≤ weight .letters t).trans_lt (rootBounds.2.2 .letters).2
    let x:=v.put 53 target.item.first
    let y:=x.put 54 target.item.second
    let d:=y.put 53 (target.skipped+target.item.first)
    have ex₁ := smallLoad (R:=R) (s:=v) (p:=v.mem 50) (offset:=4) rfl floor (by omega) firstWord firstFit
    have ex₂ := smallLoad (R:=R) (s:=x) (p:=v.mem 50) (offset:=5)
      (updateAway _ _ _ _ (by decide)) floor (by omega)
      ((updateAway _ _ _ _ (by omega)).trans secondWord) secondFit
    have s53 : y.mem 53=target.item.first := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
    have s52 : y.mem 52=target.skipped := (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans skipped)
    have e : (reg 52+reg 53 : Expr).eval y.mem=target.skipped+target.item.first := by
      change y.mem 52+y.mem 53=_
      rw [s52,s53]
    have work : BEval R readFields v 3 d :=
      .seq (putReg ex₁.1 ex₁.2) (.seq (putReg ex₂.1 ex₂.2)
        (putReg (e:=reg 52+reg 53) ⟨onReg (by decide) (by omega) s52,onReg (by decide) firstFit s53⟩ e))
    have coord : d.mem 53=target.skipped+target.item.first := updateAt _ _ _
    have flag : d.mem 54=(if (FrozenAnchorCoordinates.readTree 0 rank node).1.2 then 1 else 0) := by
      have tag : d.mem 54=target.item.live :=
        (updateAway _ _ _ _ (by decide)).trans ((updateAt _ _ _).trans equals.2.1)
      have flagEq : decide (target.item.live=1)=(FrozenAnchorCoordinates.readTree 0 rank node).1.2 := congrArg Prod.snd equal
      rw [tag,←flagEq]
      have atMost := equals.2.2
      have state : target.item.live=0 ∨ target.item.live=1 := by omega
      rcases state with value|value <;> simp [value]
    refine ⟨1+a+3,d,?_,.seq loc work,coord.trans ?_,coord.symm ▸ posFit,flag,f.1.symm,f.2.1.symm,?_⟩
    · change height t ≤ 2*h at ht
      omega
    · rw [equals.1];exact congrArg Prod.fst equal
    · intro i miss
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
      obtain ⟨h50,h51,h52,h53,h54⟩:=miss
      exact (updateAway y 53 i _ h53).trans ((updateAway x 54 i _ h54).trans
        ((updateAway v 53 i _ h53).trans (f.2.2 i h50 h51 h52)))
  · dsimp [NativeReadFrozenOrdinal.program,locator,readFields,MeasuredAnchorRAMLookup.program,path,leftChild,rightChild,field,Cmd.room,Expr.need,Axis.field]
    decide
