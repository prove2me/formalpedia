-- Prove2me | solution 1 for DynApproxIdx.Main.native_route_errata_suffix_symbols
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:42:01.325054+00:00
-- url     : https://prove2.me/submissions/f9cd1dab-01bf-44ed-b5ff-e410533ad756

import Definitions.hex_78.hex_3a.Def_DynApproxIdx_Main_NativeErrataSuffixSymbolView
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_82.hex_e8.Thm_DynApproxIdx_Main_native_materialize_dense_rank_array
import Theorems.hex_c2.hex_37.Thm_DynApproxIdx_Main_native_build_stable_errata_symbol_routing

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSuffixSymbolView DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd buckets projection queue nodes tags ranks other)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem small (r : ℕ) (h : r∈([47,12,10] : List ℕ)) : r < 63 := by simp at h;omega

private theorem prepare {R g n : ℕ} (u : NatState) (low : 128 ≤ g) (bounds : arenaEnd g n < R)
    (base : u.mem 47=g) (count : u.mem 50=n) :
    ∃ d,BEval R publish u 6 d ∧ d.mem 9=n ∧ d.mem 11=0 ∧ d.mem 13=tags g ∧ d.mem 8=ranks g n ∧
      d.mem 17=ranks g n ∧ d.mem 1=n ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠9 → j≠11 → j≠13 → j≠8 → j≠17 → j≠1 → d.mem j=u.mem j := by
  have t := bounds
  unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at t
  let a:=u.put 9 n
  let b:=a.put 11 0
  let c:=b.put 13 (tags g)
  let e:=c.put 8 (ranks g n)
  let f:=e.put 17 (ranks g n)
  let d:=f.put 1 n
  have one : BEval R (.set 9 (reg 50)) u 1 a := putValue (regVal u 50 _ (by decide) count (by omega))
  have two : BEval R (.set 11 0) a 1 b := .set (by change 0 < R;omega)
  have baseB : b.mem 47=g := by simpa [b,a,NatState.put] using base
  have three : BEval R (.set 13 (reg 47+36)) b 1 c := putValue
    (addVal (regVal b 47 _ (by decide) baseB (by omega)) (⟨rfl,by change 36 < R;omega⟩ : val R b 36 36))
  have c13 : c.mem 13=tags g := by simp [c,NatState.put]
  have c9 : c.mem 9=n := by simp [c,b,a,NatState.put]
  have tagFit : tags g < R := by unfold tags;omega
  have rankFit : ranks g n < R := by unfold ranks tags;omega
  have four : BEval R (.set 8 (reg 13+reg 9)) c 1 e :=
    putValue (addVal (regVal c 13 _ (by decide) c13 tagFit) (regVal c 9 _ (by decide) c9 (by omega)))
  have five : BEval R (.set 17 (reg 8)) e 1 f := putValue (regVal e 8 _ (by decide) (by simp [e,NatState.put]) rankFit)
  have six : BEval R (.set 1 (reg 9)) f 1 d :=
    putValue (regVal f 9 _ (by decide) (by simpa [f,e,NatState.put] using c9) (by omega))
  refine ⟨d,.seq one (.seq two (.seq three (.seq four (.seq five (.seq six (.skip _)))))),
    by simp [d,f,e,c,b,a,NatState.put],by simp [d,f,e,c,b,NatState.put],by simp [d,f,e,c,NatState.put],
    by simp [d,f,e,NatState.put],by simp [d,f,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v w y z r
  simp [d,f,e,c,b,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w,
    Function.update_of_ne y,Function.update_of_ne z,Function.update_of_ne r]

theorem solution : NativeErrataSuffixSymbolView.Spec := by
  constructor
  · intro back σ frame g q table tmp height parts ks s ready n ts m
    let R:=cap σ
    obtain ⟨lo,hi⟩:=ready.frameFit
    obtain ⟨frameR,sizeR,stored⟩:=ready.ready
    obtain ⟨tmpFit,tableFit⟩:=ready.tableFit
    have gLo:=ready.base
    have room:=ready.arena
    have limit := room
    unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at limit
    have bounds (j : ℕ) (onList : j∈([g,tmp,table] : List ℕ)) : j < R := by simp at onList;omega
    obtain ⟨u,first,got,_,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=39) (rs:=[47,12,10]) (xs:=[g,tmp,table]) lo (by exact hi) frameR rfl
      (by decide) small bounds stored
    have regs : u.mem 47=g ∧ u.mem 12=tmp ∧ u.mem 10=table := by simpa using got
    have u50 := (heapU 50 (by decide)).trans sizeR
    obtain ⟨v,start,v9,v11,v13,v8,v17,v1,vi,vo,heapV⟩:=prepare u gLo room regs.1 u50
    have rankLo : 128 ≤ ranks g n := by unfold ranks tags;omega
    have rankHi : ranks g n+n < R := by unfold ranks tags;omega
    obtain ⟨a,w,ab,dense,ids,_,wi,wo,heapW⟩:=native_materialize_dense_rank_array.1 R (ranks g n) n v
      rankLo rankHi v17 v1
    have kept (r : ℕ) (small : r < 64) (ne : r≠62) : w.mem r=v.mem r := heapW r ne (Or.inl (by omega))
    have v47 := (heapV 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.1
    have v12 := (heapV 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.2.1
    have v10 := (heapV 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.2.2
    have call : Ready g tmp table n w := ⟨(kept 47 (by decide) (by decide)).trans v47,
      (kept 12 (by decide) (by decide)).trans v12,(kept 10 (by decide) (by decide)).trans v10,
      (kept 9 (by decide) (by decide)).trans v9,(kept 11 (by decide) (by decide)).trans v11,
      (kept 13 (by decide) (by decide)).trans v13,(kept 8 (by decide) (by decide)).trans v8,ids⟩
    have frame (j : ℕ) (low : 128 ≤ j) (off : j < ranks g n ∨ ranks g n+n ≤ j) : w.mem j=s.mem j :=
      (heapW j (by omega) off).trans ((heapV j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (heapU j (fun hj=>by have := small j hj;omega)))
    obtain ⟨b,bank,d,order,trace,bb,run,fromBank,chosen,perm,exactOrder,words,good,keyEq,records,tree,
      visits,visited,tracePerm,traceData,shapes,di,doo,done⟩:=native_build_stable_errata_symbol_routing.1
        back σ g q (ranks g n) table tmp 0 height parts ks w (ready.decode w call frame)
    change b ≤ (15*parts+4*height+28)*n+28+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    refine ⟨(3+(6+a))+b,bank,d,order,trace,?_,.seq (.seq first (.seq start dense)) run,
      fromBank,chosen,perm,exactOrder,words,good,keyEq,records,tree,visits,visited,tracePerm,traceData,shapes,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · rw [show (15*parts+4*height+31)*n=(15*parts+4*height+28)*n+3*n by ring]
      omega
    · intro j low off tmpOff
      have ranksOff : j < ranks g n ∨ ranks g n+n ≤ j := by
        unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at off
        unfold ranks tags
        omega
      exact (done j low off tmpOff).trans (frame j low ranksOff)
  · intro back
    have higher : publish.room := by dsimp [publish,cmds,Cmd.room,Expr.need];decide
    exact ⟨⟨(native_save_and_restore_errata_call_frame.2.2 39 [47,12,10] small).2,higher,native_materialize_dense_rank_array.2⟩,
      native_build_stable_errata_symbol_routing.2 back⟩
