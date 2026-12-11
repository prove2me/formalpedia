-- Prove2me | solution 1 for DynApproxIdx.Main.native_initialize_errata_family_staging_queues
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:55:24.13837+00:00
-- url     : https://prove2.me/submissions/969594ed-72f7-4d1e-b601-eaf15e29da0a

import Definitions.hex_ad.hex_e0.Def_DynApproxIdx_Main_NativeErrataFamilyQueueSetup
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataFamilyQueueSetup DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeSortAndInstallTerminal (Parameters)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem saveValues {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (low : 128 ≤ frame) (fit : frame+k+rs.length<R) (ptr : s.mem 63=frame)
    (small : ∀j∈rs,j<63) (rdy : rs.map s.mem=xs) (vals : ∀j∈xs,j<R) :
    ∃ d,BEval R (NativeErrataCallFrame.save k rs) s rs.length d ∧ wordsAt d.mem (frame+k) xs ∧
      d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j < frame+k ∨ frame+k+rs.length ≤ j → d.mem j=s.mem j := by
  have values (j : ℕ) (h : j∈rs) : j<63 ∧ s.mem j<R := ⟨small j h,vals _ (rdy ▸ List.mem_map_of_mem h)⟩
  obtain ⟨d,run,stored,d63,di,doo,heap⟩:=native_save_and_restore_errata_call_frame.1 R frame k rs s low fit ptr values
  exact ⟨d,run,rdy ▸ stored,d63,di,doo,heap⟩


private def StateAt (frame kind k lower reach : ℕ) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 47=kind ∧ u.mem 48=k ∧ u.mem 49=lower ∧ u.mem 50=reach ∧ u.mem 57=0

private theorem writerRegs (j : ℕ) (hit : j∈registers) : j<63 := by simp [registers] at hit;omega
private theorem lone (j : ℕ) (hit : j∈([58] : List ℕ)) : j<63 := by simp at hit;omega

private theorem install {R frame kind k lower reach base : ℕ} (p : ℕ×ℕ) (u : NatState)
    (floor : 128 ≤ frame) (src : frame+p.1+1<R) (dst : frame+p.2+6<R)
    (controls : StateAt frame kind k lower reach u) (vals : ∀j∈[kind,k,lower,reach,base,0],j<R)
    (stored : u.mem (frame+p.1)=base) :
    ∃ d,BEval R (write p) u 7 d ∧ StateAt frame kind k lower reach d ∧
      wordsAt d.mem (frame+p.2) [kind,k,lower,reach,base,0] ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀j,j≠58 → (j < frame+p.2 ∨ frame+p.2+6≤j) → d.mem j=u.mem j := by
  have sources : wordsAt u.mem (frame+p.1) [base] := by
    intro i ib
    have iz : i=0 := by simp at ib;omega
    subst i
    simpa using stored
  have value : ∀j∈[base],j<R := by intro j h;simp at h;subst j;exact vals _ (by simp)
  obtain ⟨v,pick,args,v63,vi,vo,heapV⟩:=restoreControls
    (R:=R) (frame:=frame) (k:=p.1) (rs:=[58]) (xs:=[base]) floor src controls.1 rfl (by decide)
    lone value sources
  have v58 : v.mem 58=base := by simpa using args
  obtain ⟨u63,u47,u48,u49,u50,u57⟩:=controls
  have order : registers.map v.mem=[kind,k,lower,reach,base,0] := by
    simp [registers,v58,(heapV 47 (by decide)).trans u47,(heapV 48 (by decide)).trans u48,
      (heapV 49 (by decide)).trans u49,(heapV 50 (by decide)).trans u50,(heapV 57 (by decide)).trans u57]
  obtain ⟨d,save,params,d63,di,doo,heapD⟩:=saveValues
    (R:=R) (frame:=frame) (k:=p.2) (rs:=registers) floor dst v63 writerRegs order vals
  have same (j : ℕ) (neq : j≠58) (lo : j < frame) : d.mem j=u.mem j :=
    (heapD _ (Or.inl (by omega))).trans (heapV _ (by simpa using neq))
  exact ⟨d,.seq pick save,⟨d63,(same 47 (by decide) (by omega)).trans u47,(same 48 (by decide) (by omega)).trans u48,
    (same 49 (by decide) (by omega)).trans u49,(same 50 (by decide) (by omega)).trans u50,
    (same 57 (by decide) (by omega)).trans u57⟩,params,di.trans vi,doo.trans vo,
    fun j away off=>(heapD _ off).trans (heapV _ (by simpa using away))⟩

private theorem installMany {R frame kind k lower reach : ℕ} (bases : ℕ→ℕ) (ps : List (ℕ×ℕ)) (u : NatState)
    (floor : 128 ≤ frame) (fit : frame+104<R)
    (controls : StateAt frame kind k lower reach u)
    (limits : ∀p∈ps,99≤p.1 ∧ p.1<104 ∧ 64≤p.2 ∧ p.2+6≤94)
    (apart : ps.Pairwise (fun p q=>p.2+6≤q.2))
    (baseAt : ∀p∈ps,bases p.1<R ∧ u.mem (frame+p.1)=bases p.1)
    (params : kind<R ∧ k<R ∧ lower<R ∧ reach<R) :
    ∃ d,BEval R (writes ps) u (7*ps.length) d ∧ StateAt frame kind k lower reach d ∧
      (∀p∈ps,wordsAt d.mem (frame+p.2) [kind,k,lower,reach,bases p.1,0]) ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀j,j≠58 → (∀p∈ps,j < frame+p.2 ∨ frame+p.2+6≤j) → d.mem j=u.mem j := by
  induction ps generalizing u with
  | nil => exact ⟨u,.skip u,controls,by simp,rfl,rfl,fun _ _ _=>rfl⟩
  | cons p ps ih =>
    have here : p∈p::ps := by simp
    obtain ⟨sl,sh,dl,dh⟩:=limits p here
    obtain ⟨bFit,bAt⟩:=baseAt p here
    have dataFit (j : ℕ) (hit : j∈[kind,k,lower,reach,bases p.1,0]) : j<R := by
      obtain ⟨_,_,_,_⟩:=params
      simp at hit
      omega
    obtain ⟨v,head,valid,header,vi,vo,heapV⟩:=install p u floor (by omega) (by omega) controls dataFit bAt
    obtain ⟨sep,ss⟩:=List.pairwise_cons.mp apart
    have there : ∀q∈ps,q∈p::ps := fun q h=>List.mem_cons_of_mem _ h
    have next (q : ℕ×ℕ) (hit : q∈ps) : bases q.1<R ∧ v.mem (frame+q.1)=bases q.1 := by
      obtain ⟨l,_,_,_⟩:=limits q (there q hit)
      obtain ⟨fitQ,atQ⟩:=baseAt q (there q hit)
      exact ⟨fitQ,(heapV _ (by omega) (Or.inr (by omega))).trans atQ⟩
    obtain ⟨d,tail,state,ready,di,doo,heapD⟩:=ih v valid (fun q h=>limits q (there q h)) ss next
    have run : BEval R (writes (p::ps)) u (7+7*ps.length) d := .seq head tail
    refine ⟨d,by simpa [Nat.mul_succ,Nat.add_comm] using run,state,?_,di.trans vi,doo.trans vo,?_⟩
    · intro q hit
      rcases List.mem_cons.mp hit with rfl | inTail
      · intro j jb
        have jFit : j<6 := jb
        refine (heapD _ (by omega) ?_).trans (header j jb)
        intro q hit
        have := sep q hit
        exact Or.inl (by omega)
      · exact ready q inTail
    · intro j no outside
      exact (heapD _ no (fun q h=>outside q (there q h))).trans (heapV _ no (outside p here))

private theorem firstControls {R frame k l m : ℕ} (s : NatState) (low : 128≤frame) (fit : frame+104<R)
    (reachFit : m+1<R) (rdy : Ready frame k l m s) :
      ∃u,BEval R sameControls s 2 u ∧ StateAt frame 1 k l m u ∧ u.input=s.input ∧ u.output=s.output ∧
        ∀j,j≠50 → j≠57 → u.mem j=s.mem j := by
  obtain ⟨s63,s47,s48,s49,s50⟩:=rdy
  let v:=s.put 50 m
  let u:=v.put 57 0
  have step : BEval R (.set 50 (reg 50-1)) s 1 v := by
    have e : (reg 50-1).eval s.mem=m := by change s.mem 50-1=m;rw [s50];omega
    exact putValue ⟨e,⟨Or.inl (by decide),s50.symm ▸ reachFit⟩,by change 1<R;omega⟩
  have clear : BEval R (.set 57 0) v 1 u := .set (by change 0<R;omega)
  exact ⟨u,.seq step (.seq clear (.skip _)),by simp [StateAt,u,v,NatState.put,s63,s47,s48,s49],rfl,rfl,
    fun j a b=>by simp [u,v,NatState.put,Function.update_of_ne b,Function.update_of_ne a]⟩

private theorem nextControls {R frame k l m : ℕ} (s : NatState) (low : 128≤frame) (fit : frame+104<R)
    (lowerFit : l<R) (rdy : StateAt frame 1 k l m s) :
      ∃u,BEval R lowerControls s 3 u ∧ StateAt frame 0 k 0 l u ∧ u.input=s.input ∧ u.output=s.output ∧
        ∀j,j≠47 → j≠49 → j≠50 → u.mem j=s.mem j := by
  obtain ⟨s63,s47,s48,s49,s50,s57⟩:=rdy
  let v:=s.put 47 0
  let w:=v.put 50 l
  let u:=w.put 49 0
  have step1 : BEval R (.set 47 0) s 1 v := .set (by change 0<R;omega)
  have step2 : BEval R (.set 50 (reg 49)) v 1 w :=
    putValue (regVal v 49 _ (by decide) (by simpa [v,NatState.put] using s49) lowerFit)
  have step3 : BEval R (.set 49 0) w 1 u := .set (by change 0<R;omega)
  exact ⟨u,.seq step1 (.seq step2 (.seq step3 (.skip _))),by simp [StateAt,u,v,w,NatState.put,s63,s48,s57],rfl,rfl,
    fun j a b c=>by simp [u,v,w,NatState.put,Function.update_of_ne a,Function.update_of_ne c,Function.update_of_ne b]⟩

theorem solution : NativeErrataFamilyQueueSetup.Spec := by
  constructor
  · intro R frame k l m bases s low fit kFit lFit mFit ready qs
    obtain ⟨u,sameRun,uControl,ui,uo,heapU⟩:=firstControls s low fit mFit ready
    obtain ⟨bFit,bAt⟩:=qs same (by simp [all])
    have bU : u.mem (frame+same.1)=bases same.1 := (heapU _ (by omega) (by omega)).trans bAt
    have bound (j : ℕ) (h : j∈[1,k,l,m,bases same.1,0]) : j<R := by simp at h;omega
    obtain ⟨v,sameWrite,vControl,atSame,vi,vo,heapV⟩:=install same u low
      (by change frame+99+1<R;omega) (by change frame+64+6<R;omega) uControl bound bU
    obtain ⟨w,lowerRun,wControl,wi,wo,heapW⟩:=nextControls v low fit lFit vControl
    have lowerBounds (p : ℕ×ℕ) (h : p∈lower) : 99≤p.1 ∧ p.1<104 ∧ 64≤p.2 ∧ p.2+6≤94 := by
      simp [lower] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide
    have loc (p : ℕ×ℕ) (h : p∈lower) : bases p.1<R ∧ w.mem (frame+p.1)=bases p.1 := by
      have lBound := (lowerBounds p h).1
      obtain ⟨ptr,atS⟩:=qs p (by simp [all,h])
      refine ⟨ptr,(heapW _ (by omega) (by omega) (by omega)).trans ((heapV _ (by omega) (Or.inr ?_)).trans ((heapU _ (by omega) (by omega)).trans atS))⟩
      change frame+64+6≤frame+p.1
      omega
    obtain ⟨d,lowerWrite,dControl,atLower,di,doo,heapD⟩:=installMany (R:=R) (frame:=frame)
      (kind:=0) (k:=k) (lower:=0) (reach:=l) bases lower w low fit wControl lowerBounds (by decide) loc
      ⟨by omega,kFit,by omega,lFit⟩
    have duration : BEval R program s 40 d := .seq sameRun (.seq sameWrite (.seq lowerRun lowerWrite))
    refine ⟨d,duration,dControl.1,⟨?_,atLower⟩,di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · intro j jb
      have jFit : j<6 := jb
      have places : ∀p∈lower,70≤p.2 := by
        intro p hit
        simp [lower] at hit
        rcases hit with rfl|rfl|rfl|rfl <;> decide
      have base : same.2=64 := rfl
      refine (heapD _ (by omega) ?_).trans ((heapW _ (by omega) (by omega) (by omega)).trans (atSame j jb))
      intro p hit
      have := places p hit
      exact Or.inl (by omega)
    · intro j keep apart
      simp only [scratch,List.mem_cons,List.mem_nil_iff,or_false,not_or] at keep
      have rel (p : ℕ×ℕ) (h : p∈lower) : j < frame+p.2 ∨ frame+p.2+6≤j := by
        obtain ⟨_,_,room,make⟩:=lowerBounds p h
        unfold outside at apart
        omega
      exact (heapD _ (by omega) rel).trans ((heapW _ (by omega) (by omega) (by omega)).trans
        ((heapV _ (by omega) (by change j < frame+64 ∨ frame+64+6≤j;unfold outside at apart;omega)).trans (heapU _ (by omega) (by omega))))
  · have writeRoom (p : ℕ×ℕ) : (write p).room :=
      ⟨(native_save_and_restore_errata_call_frame.2.2 p.1 [58] lone).2,
        (native_save_and_restore_errata_call_frame.2.2 p.2 registers writerRegs).1⟩
    have writesRoom (ps : List (ℕ×ℕ)) : (writes ps).room := by
      induction ps with
      | nil => trivial
      | cons p ps ih => exact ⟨writeRoom p,ih⟩
    refine ⟨?_,writeRoom same,?_,writesRoom lower⟩
    · dsimp [sameControls,cmds,Cmd.room,Expr.need];decide
    · dsimp [lowerControls,cmds,Cmd.room,Expr.need];decide
