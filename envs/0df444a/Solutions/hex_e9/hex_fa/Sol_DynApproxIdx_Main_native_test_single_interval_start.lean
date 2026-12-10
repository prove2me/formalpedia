-- Prove2me | solution 1 for DynApproxIdx.Main.native_test_single_interval_start
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T12:02:57.226255+00:00
-- url     : https://prove2.me/submissions/3f1436a2-d98e-44d7-b77e-4231a8658d69

import Definitions.hex_02.hex_38.Def_DynApproxIdx_Main_NativeDirectCandidate
import Theorems.hex_a7.hex_1c.Thm_DynApproxIdx_Main_native_all_script_start_match
import Definitions.hex_65.hex_ba.Def_DynApproxIdx_Main_NativeApproximateWindow
import Theorems.hex_b9.hex_16.Thm_DynApproxIdx_Main_native_bounded_approximate_match_path
import Theorems.hex_05.hex_b5.Thm_DynApproxIdx_Main_indexed_short_window_occurrences
import Theorems.hex_e2.hex_06.Thm_DynApproxIdx_Main_indexed_named_fragment_lce
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeApproximateStart DynApproxIdx.Main.NativeApproximatePath
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


open DynApproxIdx.Main.NativeDirectCandidate
open IndexedFragmentKeys NamedFragmentLCE ShortWindow
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem storeV {R x j : ℕ} {s : NatState} {a e : Expr} (addr : V R s a j) (high : 128 ≤ j) (v : V R s e x) :
    BEval R (.store a e) s 1 (s.put j x) := by
  have ev : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (Or.inr (addr.2 ▸ high)) v.1
  rwa [addr.2,v.2] at ev

private theorem minusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a-b) (x-y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.sub l.2 r.2⟩
private theorem chosen (xs : List ℕ) (f : ℕ→ShortWindow.Measure) :
    positions (xs.map (fun a => (a,f a)))=xs.filter (fun a => (f a).score>0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases keep : (f a).score>0 <;> simp [positions,keep] at ih ⊢ <;> exact ih

private theorem indexed : IndexedDirectSpec := by
  intro ops P T names pi ti Pnames Tnames κ k a
  let A:=encode names pi
  let B:=encode names ti
  have oracle:∀p q, (ShortWindow.lce A B P.length T.length p q).1=reads P T p q:=by
    intro p q
    by_cases ha:p≤P.length
    · by_cases hb:q≤T.length
      · exact (indexed_named_fragment_lce ops P T p q ha hb names Pnames Tnames).1
      · have d:T.drop q=[]:=List.drop_eq_nil_of_le (by omega)
        have z:T.length-q=0:=by omega
        have lcpnil (xs:List ℕ):lcp xs []=0:=by cases xs <;>rfl
        simp [ShortWindow.lce,NamedFragmentLCE.search,z,TerminalPrefixSearch.seek,reads,d,lcpnil]
    · have d:P.drop p=[]:=List.drop_eq_nil_of_le (by omega)
      have z:P.length-p=0:=by omega
      simp [ShortWindow.lce,NamedFragmentLCE.search,z,TerminalPrefixSearch.seek,reads,d,lcp]

  let n:=NativeDirectCandidate.terminal T.length a P.length k
  have membership : a∈candidates P.length k a n ↔ a+(P.length-k) ≤ T.length := by
    have le : a+(P.length-k) ≤ a+P.length+k := by omega
    unfold candidates
    by_cases h : a+(P.length-k) ≤ n
    · rw [if_pos h];have up : n ≤ T.length:=Nat.min_le_right ..;simp [show a+(P.length-k) ≤ T.length by omega]
    · have off : ¬ a+(P.length-k) ≤ T.length := by unfold n NativeDirectCandidate.terminal at h;omega
      rw [if_neg h];simp [off]
  have same : 0<(visit (canEdit κ) (ShortWindow.lce A B P.length T.length) k 0 a P.length (n-a)).score ↔
      0<(visit (canEdit κ) (fun u v=>(reads P T u v,0)) k 0 a P.length (n-a)).score := by
    rw [native_bounded_approximate_match_path.2.2,native_bounded_approximate_match_path.2.2];simp only [oracle]
  apply Bool.eq_iff_iff.mpr
  change (positions (trials κ A B P.length T.length k a (a+P.length+k))).contains a=true ↔ _
  rw [List.contains_iff_mem,trials,chosen,List.mem_filter]
  change ((a∈candidates P.length k a n) ∧ decide (0<_) = true) ↔ decide (_ ∧ _) = true
  simp only [decide_eq_true_eq,membership];exact and_congr_right (fun _=>same)
private theorem natural : NativeDirectSpec := by
  intro R tmp da db ta tb k a name inv P T rs κ s edit tl tr daFit dbFit rowsFit kFit aFit pFit tFit enum directory anchor inputs
  obtain ⟨cand,plen,tlen,credit⟩:=inputs
  have va:=regV (R:=R) s 20 a (by decide) aFit cand
  have vm:=regV (R:=R) s 62 P.length (by decide) pFit plen
  have vk:=regV (R:=R) s 60 k (by decide) kFit credit
  have vt:=regV (R:=R) s 63 T.length (by decide) tFit tlen
  have req:=plusV va (minusV vm vk)
  have cond : (reg 63).small R s.mem ∧ (reg 20+(reg 62-reg 60)).small R s.mem:=⟨vt.1,req.1⟩
  by_cases impossible : T.length<a+(P.length-k)
  · let d:=s.put 22 0
    have out : BEval R (.set 22 0) s 1 d:=setV (litV _ 0 (by omega))
    exact ⟨2,d,by omega,.yes cond (by rw [vt.2];change T.length<s.mem 20+(s.mem 62-s.mem 60);omega) out,
      by simp [d,NatState.put,verdict,show ¬a+(P.length-k)≤T.length by omega],rfl,rfl,fun j _ ne _=>keep _ _ _ _ ne⟩
  · have fits : a+(P.length-k) ≤ T.length:=by omega
    let finish:=NativeDirectCandidate.terminal T.length a P.length k
    have lo : a ≤ finish := by unfold finish NativeDirectCandidate.terminal;omega
    have high : finish ≤ T.length := Nat.min_le_right ..
    let u:=s.put 19 0
    let v:=u.put 61 0
    let d:=v.put 63 (finish-a)
    have frameV (j : ℕ) (n0:j≠19) (n1:j≠61) : v.mem j=s.mem j := (keep u _ _ _ n1).trans (keep s _ _ _ n0)
    have frameD (j : ℕ) (n0:j≠19) (n1:j≠61) (n2:j≠63) : d.mem j=s.mem j :=
      (keep v _ _ _ n2).trans (frameV j n0 n1)
    have app:=plusV (plusV (regV (R:=R) v 20 a (by decide) aFit ((frameV _ (by decide) (by decide)).trans cand))
      (regV v 62 P.length (by decide) pFit ((frameV _ (by decide) (by decide)).trans plen)))
      (regV v 60 k (by decide) kFit ((frameV _ (by decide) (by decide)).trans credit))
    have cap_:=regV (R:=R) v 63 T.length (by decide) tFit ((frameV _ (by decide) (by decide)).trans tlen)
    have cl:=minusV cap_ (minusV cap_ app)
    have clipped : V R v clip finish := ⟨cl.1,cl.2.trans (by unfold finish NativeDirectCandidate.terminal;omega)⟩
    have length:=minusV clipped (regV (R:=R) v 20 a (by decide) aFit ((frameV _ (by decide) (by decide)).trans cand))
    have prep : BEval R beginJob s 3 d := .seq (setV (litV _ 0 (by omega))) (.seq (setV (litV _ 0 (by omega))) (.seq (setV length) (.skip _)))
    have old:=transDirectory da db _ _ rs directory (d:=d) (fun j hj _=>frameD j (by omega) (by omega) (by omega))
    have active : Anchor d da db tmp ta tb rs.length edit :=
      ⟨(frameD _ (by decide) (by decide) (by decide)).trans anchor.first,(frameD _ (by decide) (by decide) (by decide)).trans anchor.second,
       (frameD _ (by decide) (by decide) (by decide)).trans anchor.depth,(frameD _ (by decide) (by decide) (by decide)).trans anchor.temp,
       (frameD _ (by decide) (by decide) (by decide)).trans anchor.topA,(frameD _ (by decide) (by decide) (by decide)).trans anchor.topB,
       (frameD _ (by decide) (by decide) (by decide)).trans anchor.canEdit⟩
    have job : NativeApproximatePath.Job d 0 a P.length (finish-a) k 0 :=
      ⟨by simp [d,v,u,NatState.put],(frameD _ (by decide) (by decide) (by decide)).trans cand,(frameD _ (by decide) (by decide) (by decide)).trans plen,
        by simp [d,NatState.put],(frameD _ (by decide) (by decide) (by decide)).trans credit,by simp [d,v,NatState.put]⟩
    obtain ⟨n,t,cost,act,score,di,doo,frame⟩:=native_all_script_start_match.1.1 R tmp da db ta tb 0 a P.length (finish-a) k 0 name inv P T rs edit d tl tr daFit dbFit rowsFit kFit enum (by omega) (by omega) old active job
    let ans:=if 0<(visit edit (fun p q=>(reads P T p q,0)) k 0 a P.length (finish-a)).score then 1 else 0
    have af : ans<R := by unfold ans;split <;>omega
    let out:=t.put 22 ans
    have store : BEval R (.set 22 (reg 6)) t 1 out:=setV (regV _ _ _ (by decide) af score)
    refine ⟨_,out,by omega,.no cond (by change s.mem 20+(s.mem 62-s.mem 60) ≤ s.mem 63;omega) (.seq prep (.seq act store)),?_,di,doo,?_⟩
    · simp [out,ans,NatState.put,verdict,fits,edit,finish]
    · intro j nr ne range
      have neq (z : ℕ) (mem : z∈NativeApproximatePath.scratch) : j≠z := fun eq=>nr (eq ▸ mem)
      exact (keep _ _ _ _ ne).trans ((frame j nr range).trans (frameD j (neq 19 (by decide)) (neq 61 (by decide)) (neq 63 (by decide))))
theorem solution : NativeDirectSpec ∧ IndexedDirectSpec ∧ NativeDirectCandidate.program.room := by
  refine ⟨natural,indexed,?_,?_,?_,?_ ,?_⟩
  · norm_num [Expr.need] <;>decide
  · norm_num [Cmd.room,Expr.need]
  · norm_num [beginJob,cmds,NativeDirectCandidate.clip,Cmd.room,Expr.need] <;>decide
  · exact native_all_script_start_match.1.2
  · norm_num [Cmd.room,Expr.need]
