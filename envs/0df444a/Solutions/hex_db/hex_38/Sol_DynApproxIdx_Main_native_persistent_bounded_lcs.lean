-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_bounded_lcs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:49:37.587029+00:00
-- url     : https://prove2.me/submissions/6133fb2a-05ad-49e7-9df5-421c31df98eb

import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativePersistentLCS
import Theorems.hex_30.hex_80.Thm_DynApproxIdx_Main_native_persistent_literal_slice_equal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynApproxIdx.Main.NativePersistentLCS DynApproxIdx.Main.ErrataDivergence
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeLiteralSliceEqual
open DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev Plan := List (ℕ×Expr×ℕ)
private def committed : Plan → NatState → NatState
  | [],s=>s
  | (r,_,v)::ps,s=>committed ps (s.put r v)
private def accepted (R:ℕ) : Plan → NatState → Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ accepted R ps (s.put r v)
private def cmdPlan (a:Plan) := assigns (a.map (fun v=>(v.1,v.2.1)))
private theorem planEval {R} (a:Plan) (s:NatState) (ok:accepted R a s) :
    BEval R (cmdPlan a) s a.length (committed a s) := by
  induction a generalizing s with
  | nil=>exact .skip _
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨eq,b,next⟩:=ok
    have fst:BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set b
    change BEval R (.seq (.set r e) (cmdPlan t)) s (t.length+1) (committed t (s.put r x))
    rw [Nat.add_comm];exact Executes.seq fst (ih _ next)
private theorem planFrame (a:Plan) (s:NatState) : let u:=committed a s
    u.input=s.input ∧ u.output=s.output ∧ ∀j,(∀k∈a,j≠k.1) → u.mem j=s.mem j:=by
  induction a generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨ip,ot,keep⟩:=ih (s.put r x)
    refine ⟨ip,ot,?_⟩;intro j nj
    apply (keep j (fun k h=>nj _ (by simp [h]))).trans
    have diff:j≠r:=nj (r,e,x) (List.mem_cons_self ..)
    simp [NatState.put,Function.update_of_ne diff]


private structure Frame (K:Finset ℕ) (q:ℕ) (s d:NatState) : Prop where
  inp:d.input=s.input
  out:d.output=s.output
  mem:∀j,j∉K → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j
private theorem Frame.refl {K q} (s:NatState):Frame K q s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.trans {K q s v d} (a:Frame K q s v) (b:Frame K q v d):Frame K q s d:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rg=>(b.mem j nr rg).trans (a.mem j nr rg)⟩
private theorem Frame.widen {I K q s d} (a:Frame I q s d) (sub:I⊆K):Frame K q s d:=
  ⟨a.inp,a.out,fun j nr rg=>a.mem j (fun h=>nr (sub h)) rg⟩
private theorem Frame.reg {I q s d} (f:Frame I q s d) (ql:128≤q) (j:ℕ) (small:j<64) (nr:j∉I):d.mem j=s.mem j:=
  f.mem j nr (Or.inl (by omega))
private theorem Frame.heap {I q s d} (f:Frame I q s d) (j:ℕ) (rng:∀a∈I,a<64) (lo:128≤j) (hi:j<q):d.mem j=s.mem j:=
  f.mem j (fun h=>by have :=rng j h;omega) (Or.inl (by omega))

private theorem smallLCE (i:ℕ) (h:i∈NativePersistentLCS.scratch):i<64:=by
  simp [NativePersistentLCS.scratch,NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem lceFrame {q s d} (f:Frame NativeLiteralSliceEqual.scratch q s d):Frame NativePersistentLCS.scratch q s d:=f.widen (Finset.subset_union_left ..)
private theorem planChanges {I q} (a:Plan) (s:NatState) (keys:∀k∈a,k.1∈I) : Frame I q s (committed a s):=by
  obtain ⟨ip,ot,keep⟩:=planFrame a s
  exact ⟨ip,ot,fun j nj _=>keep j (fun k inc eq=>nj (eq ▸ keys k inc))⟩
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
private theorem rowFit {R q d name inv op xs a m} (ok:RowSource R q d name inv op xs a m) (zero:0<R):xs.length<R:=by
  rw [←ok.content]
  obtain ⟨row,t,decode⟩:=a;cases t with
  | none=>exact zero
  | some t=>exact ok.tree.2.count

@[local simp] private theorem eadd (a b:Expr) (m:ℕ→ℕ):(a+b).eval m=a.eval m+b.eval m:=rfl
@[local simp] private theorem esub (a b:Expr) (m:ℕ→ℕ):(a-b).eval m=a.eval m-b.eval m:=rfl
@[local simp] private theorem emul (a b:Expr) (m:ℕ→ℕ):(a*b).eval m=a.eval m*b.eval m:=rfl
@[local simp] private theorem sadd (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a+b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ssub (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a-b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem smul (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a*b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
private theorem lcp_test (a b : Word) (n : ℕ) (ba : n≤a.length) (bb : n≤b.length) :
    a.take n=b.take n ↔ n≤lcp a b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    cases a with
    | nil => simp at ba
    | cons x a =>
      cases b with
      | nil => simp at bb
      | cons y b =>
        by_cases h : x=y
        · subst y;simp only [List.take_succ_cons,List.cons.injEq,true_and,lcp,ite_true]
          rw [ih a b (by simpa using ba) (by simpa using bb)];omega
        · simp [lcp,h]

@[local simp] private theorem ediv (a b:Expr) (m:ℕ→ℕ):(a/b).eval m=a.eval m/b.eval m:=rfl
@[local simp] private theorem sdiv (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a/b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
private theorem populations {R q ta tb da db name inv m xs ys} (rs:List Round)
    (dir:Directory R q ta tb name inv m da db xs ys rs) (pos:1<R) : xs.length<R ∧ ys.length<R:=by
  cases rs with
  | nil=>obtain ⟨a,b⟩:=dir;exact ⟨a.single.trans_lt pos,b.single.trans_lt pos⟩
  | cons h t=>exact ⟨rowFit dir.1 (by omega),rowFit dir.2.1 (by omega)⟩
private theorem steady {q ltR rtR ta tb levels l r N s d} (ql:128≤q) (f:Frame NativePersistentLCS.scratch q s d)
    (h:Inputs s ltR rtR q ta tb levels l r N):Inputs d ltR rtR q ta tb levels l r N:=
  ⟨(f.reg ql 16 (by decide) (by decide)).trans h.first,(f.reg ql 17 (by decide) (by decide)).trans h.second,
   (f.reg ql 18 (by decide) (by decide)).trans h.depth,(f.reg ql 37 (by decide) (by decide)).trans h.temp,
   (f.reg ql 42 (by decide) (by decide)).trans h.topA,(f.reg ql 59 (by decide) (by decide)).trans h.topB,
   (f.reg ql 19 (by decide) (by decide)).trans h.left,(f.reg ql 20 (by decide) (by decide)).trans h.right,
   (f.reg ql 21 (by decide) (by decide)).trans h.limit⟩
private def stagePlan (da db c l r lo len:ℕ):Plan:=
  let m:=len/2;let test:=lo+m+1
  [(4,reg 23/2,m),(5,reg 22+reg 4+1,test),(27,reg 16,da),(28,reg 17,db),(29,reg 18,c),
   (32,reg 19-reg 5,l-test),(33,reg 19,l),(34,reg 20-reg 5,r-test),(35,reg 20,r)]
private theorem prepare {R q da db ta tb c l r N lo len:ℕ} (s:NatState) (input:Inputs s da db q ta tb c l r N)
    (ok:5<R) (df:da<R) (ef:db<R) (cf:c<R) (lf:l<R) (rf:r<R) (nf:N<R) (nonzero:0<len) (within:lo+len≤N)
    (base:s.mem 22=lo) (width:s.mem 23=len) :
    let m:=len/2;let test:=lo+m+1;let u:=committed (stagePlan da db c l r lo len) s
    BEval R stage s 9 u ∧ Cursor u da db q ta tb c (l-test) l (r-test) r ∧ u.mem 4=m ∧ u.mem 5=test ∧
    u.mem 22=lo ∧ u.mem 23=len ∧ Frame NativePersistentLCS.scratch q s u:=by
  intro m test u
  let pl:=stagePlan da db c l r lo len
  refine ⟨planEval pl s ?_,?_,?_,?_,?_,?_,planChanges pl s ?_⟩
  · have hb:lo<R:=by omega
    have hc:len<R:=by omega
    have half:len/2<R:=by omega
    have candidate:lo+len/2+1<R:=by omega
    have one:1<R:=by omega
    have two:2<R:=by omega
    obtain ⟨a,b,c,_,_,_,l,r,_⟩:=input
    simp [pl,stagePlan,accepted,Expr.eval,Expr.small,Op.nat,Outside,NatState.put,base,width,a,b,c,l,r,hb,hc,half,candidate,one,two,df,ef,cf,lf,rf]
  · obtain ⟨_,_,_,q,ta,tb,_,_,_⟩:=input
    constructor <;>simp [u,m,test,stagePlan,committed,NatState.put, *]
  · simp [u,m,stagePlan,committed,NatState.put]
  · simp [u,m,test,stagePlan,committed,NatState.put]
  · simp [u,stagePlan,committed,NatState.put,base]
  · simp [u,stagePlan,committed,NatState.put,width]
  · intro k h;simp [pl,stagePlan] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide

private theorem updateHit {R q len m test:ℕ} (s:NatState) (ok:1<R) (lf:len<R) (mf:m<R) (tf:test<R) (passed:s.mem 30=1)
    (half:s.mem 4=m) (candidate:s.mem 5=test) (width:s.mem 23=len):
    let u:=(s.put 22 test).put 23 (len-m-1)
    BEval R afterProbe s 3 u ∧ u.mem 22=test ∧ u.mem 23=len-m-1 ∧ Frame NativePersistentLCS.scratch q s u:=by
  intro u
  let pl:Plan:=[(22,reg 5,test),(23,reg 23-reg 4-1,len-m-1)]
  have patch:BEval R (assigns [(22,reg 5),(23,reg 23-reg 4-1)]) s 2 u:=planEval pl s (by
    simp [pl,accepted,Expr.eval,Expr.small,Outside,NatState.put,candidate,width,half,ok,lf,mf,tf])
  have run:BEval R afterProbe s 3 u:=.yes ⟨by change 0<R;omega,⟨Or.inl (by decide),passed ▸ ok⟩⟩
    (by change 0<s.mem 30;omega) patch
  refine ⟨run,by simp [u,NatState.put],by simp [u,NatState.put],planChanges pl s ?_⟩
  intro k h;simp [pl] at h;rcases h with rfl|rfl <;>dsimp only <;>decide
private theorem updateMiss {R q m:ℕ} (s:NatState) (ok:1<R) (mf:m<R) (bad:s.mem 30=0) (half:s.mem 4=m):
    let u:=s.put 23 m
    BEval R afterProbe s 2 u ∧ u.mem 22=s.mem 22 ∧ u.mem 23=m ∧ Frame NativePersistentLCS.scratch q s u:=by
  intro u
  have act:BEval R (.set 23 (reg 4)) s 1 u:=by change BEval R _ s 1 (s.put 23 m);rw [←half];exact .set ⟨Or.inl (by decide),by rw [half];exact mf⟩
  have go:BEval R afterProbe s 2 u:=.no ⟨by change 0<R;omega,⟨Or.inl (by decide),by rw [bad];omega⟩⟩
    (by change s.mem 30≤0;omega) act
  let pl:Plan:=[(23,reg 4,m)]
  exact ⟨go,by simp [u,NatState.put],by simp [u,NatState.put],planChanges pl s (by intro k h;simp [pl] at h;subst k;dsimp only;decide)⟩

private theorem suffixView (a:Word) {l k:ℕ} (al:l≤a.length) (kl:k≤l):
    (a.take l).reverse.take k=((a.drop (l-k)).take k).reverse:=by
  rw [List.take_reverse,List.length_take, Nat.min_eq_left al,List.drop_take]
  congr 2
  omega
private theorem correctProbe (a b:List ℕ) {l r N k:ℕ} (al:N≤l ∧ l≤a.length) (br:N≤r ∧ r≤b.length) (kN:k≤N):
    (a.drop (l-k)).take k=(b.drop (r-k)).take k ↔ k≤ min N (lcp (a.take l).reverse (b.take r).reverse):=by
  have cmp:=lcp_test (a.take l).reverse (b.take r).reverse k (by simp;omega) (by simp;omega)
  rw [suffixView a al.2 (by omega),suffixView b br.2 (by omega),List.reverse_inj] at cmp
  rw [cmp];omega
private theorem perform {R q da db ta tb l r N lo len:ℕ} {name:ParseSymbol→ℕ} {inv:ℕ→ParseSymbol} {a b:List ℕ} {rs:List Round} (s:NatState) (ql:128≤q) (cap:q+19<R) (df:da<R) (ef:db<R)
    (cf:rs.length<R) (nf:N<R) (al:(N≤l ∧ l≤a.length)) (br:(N≤r ∧ r≤b.length)) (within:lo+len≤N) (nonzero:0<len)
    (data:Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (inp:Inputs s da db q ta tb rs.length l r N) (base:s.mem 22=lo) (width:s.mem 23=len) :
    let m:=len/2;let test:=lo+m+1;let ans:=min N (lcp (a.take l).reverse (b.take r).reverse)
    ∃ (i:ℕ) (d:NatState),i≤NativeLiteralSliceEqual.work rs+12 ∧ BEval R NativePersistentLCS.step s i d ∧
      d.mem 22=(if test≤ans then test else lo) ∧ d.mem 23=(if test≤ans then len-m-1 else m) ∧ Frame NativePersistentLCS.scratch q s d:=by
  intro m test ans
  obtain ⟨lenA,lenB⟩:=populations rs data (by omega:1<R)
  simp only [List.length_map] at lenA lenB
  have kin:test≤N:=by dsimp [test,m];omega
  let u:=committed (stagePlan da db rs.length l r lo len) s
  obtain ⟨staged,cursor,uh,uc,ub,uw,uf⟩:=prepare s inp (by omega:5<R) df ef cf (by omega:l<R) (by omega:r<R) nf nonzero within base width
  change u.mem 4=m at uh;change u.mem 5=test at uc;change u.mem 22=lo at ub;change u.mem 23=len at uw
  have stagedData:=transDirectory (d:=u) _ _ _ _ _ data (fun j=>uf.heap j smallLCE)
  obtain ⟨j,v,bound,cmp,bit,ip,ot,keep⟩:=native_persistent_literal_slice_equal.1.1 R q da db ta tb (l-test) l (r-test) r
    name inv a b rs u ql cap cf (by omega) (by omega) (by omega) (by omega) stagedData cursor
  have vf:Frame NativeLiteralSliceEqual.scratch q u v:=⟨ip,ot,keep⟩
  have merged:Frame NativePersistentLCS.scratch q s v:=uf.trans (lceFrame vf)
  have vm:v.mem 4=m:=(vf.reg ql 4 (by decide) (by decide)).trans uh
  have vt:v.mem 5=test:=(vf.reg ql 5 (by decide) (by decide)).trans uc
  have vl:v.mem 22=lo:=(vf.reg ql 22 (by decide) (by decide)).trans ub
  have vw:v.mem 23=len:=(vf.reg ql 23 (by decide) (by decide)).trans uw
  rw [show l-(l-test)=test by omega,show r-(r-test)=test by omega] at bit
  have iff':(a.drop (l-test)).take test=(b.drop (r-test)).take test ↔ test≤ans:=correctProbe a b al br kin
  by_cases hit:test≤ans
  · have yes:v.mem 30=1:=by rw [bit,if_pos (iff'.mpr hit)]
    obtain ⟨used,outlo,outlen,frame⟩:=updateHit (q:=q) v (by omega:1<R) (by omega:len<R) (by dsimp [m];omega:m<R) (by omega:test<R) yes vm vt vw
    exact ⟨9+(j+3),_,by omega,.seq staged (.seq cmp used),by rw [if_pos hit];exact outlo,by rw [if_pos hit];exact outlen,merged.trans frame⟩
  · have no:v.mem 30=0:=by rw [bit,if_neg (fun eq=>hit (iff'.mp eq))]
    obtain ⟨used,outlo,outlen,frame⟩:=updateMiss (q:=q) v (by omega:1<R) (by dsimp [m];omega:m<R) no vm
    exact ⟨9+(j+2),_,by omega,.seq staged (.seq cmp used),by rw [if_neg hit];exact outlo.trans vl,by rw [if_neg hit];exact outlen,merged.trans frame⟩

private theorem search {R q da db ta tb l r N:ℕ} {name:ParseSymbol→ℕ} {inv:ℕ→ParseSymbol} {a b:List ℕ} {rs:List Round} (fuel:ℕ) (s:NatState) (lo len:ℕ)
    (ql:128≤q) (cap:q+19<R) (df:da<R) (ef:db<R) (cf:rs.length<R) (nf:N<R) (al:(N≤l ∧ l≤a.length)) (br:(N≤r ∧ r≤b.length))
    (within:lo+len≤N) (range:len<2^fuel) (below:lo≤ min N (lcp (a.take l).reverse (b.take r).reverse)) (above:min N (lcp (a.take l).reverse (b.take r).reverse)≤lo+len)
    (data:Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (inp:Inputs s da db q ta tb rs.length l r N) (base:s.mem 22=lo) (width:s.mem 23=len) :
    ∃ (i:ℕ) (d:NatState),i≤(NativeLiteralSliceEqual.work rs+14)*fuel+1 ∧ BEval R NativePersistentLCS.loop s i d ∧
      d.mem 22=min N (lcp (a.take l).reverse (b.take r).reverse) ∧ Frame NativePersistentLCS.scratch q s d:=by
  induction fuel generalizing s lo len with
  | zero=>
    have empty:len=0:=by simp at range;omega
    have ctl:BEval R NativePersistentLCS.loop s 1 s:=.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by rw [width];omega⟩⟩
      (by change s.mem 23≤0;omega)
    exact ⟨1,s,by simp,ctl,by omega,Frame.refl _⟩
  | succ f ih=>
    by_cases empty:len=0
    · have ctl:BEval R NativePersistentLCS.loop s 1 s:=.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),by rw [width];omega⟩⟩
        (by change s.mem 23≤0;omega)
      exact ⟨1,s,by omega,ctl,by omega,Frame.refl _⟩
    · have active:0<len:=by omega
      obtain ⟨i,u,ub,step,ulo,uw,uf⟩:=perform s ql cap df ef cf nf al br within active data inp base width
      have more:=transDirectory (d:=u) _ _ _ _ _ data (fun j=>uf.heap j smallLCE)
      have next:=steady ql uf inp
      have claim:u.mem 22+u.mem 23≤N ∧ u.mem 23<2^f ∧ u.mem 22≤ min N (lcp (a.take l).reverse (b.take r).reverse) ∧ min N (lcp (a.take l).reverse (b.take r).reverse)≤u.mem 22+u.mem 23:=by
        rw [pow_succ] at range
        rw [ulo,uw];split <;>omega
      obtain ⟨j,d,jb,body,ans,df'⟩:=ih u (u.mem 22) (u.mem 23) claim.1 claim.2.1 claim.2.2.1 claim.2.2.2 more next rfl rfl
      have go:BEval R NativePersistentLCS.loop s (1+i+j) d:=.more ⟨by change 0<R;omega,⟨Or.inl (by decide),by rw [width];omega⟩⟩
        (by change 0<s.mem 23;omega) step body
      exact ⟨1+i+j,d,by rw [Nat.mul_succ];omega,go,ans,uf.trans df'⟩

private theorem natural : NativePersistentLCS.Natural:=by
  constructor
  · intro R q da db ta tb l r N name inv a b rs s ql cap df ef cf nf al br data inp
    let p:Plan:=[(22,0,0),(23,reg 21,N)]
    let u:=committed p s
    have launch:BEval R (assigns [(22,0),(23,reg 21)]) s 2 u:=planEval p s (by
      simp [p,accepted,Expr.eval,Expr.small,NatState.put,Outside,inp.limit,nf];omega)
    have frame:Frame NativePersistentLCS.scratch q s u:=planChanges p s (by intro k h;simp [p] at h;rcases h with rfl|rfl <;>dsimp only <;>decide)
    have now:=transDirectory (d:=u) _ _ _ _ _ data (fun j=>frame.heap j smallLCE)
    have enough:N<2^Nat.clog 2 (N+1):=lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
    obtain ⟨i,d,cost,body,ans,endF⟩:=search (Nat.clog 2 (N+1)) u 0 N ql cap df ef cf nf al br (by omega) enough (by omega) (by omega) now
      (steady ql frame inp) (by simp [u,p,committed,NatState.put]) (by simp [u,p,committed,NatState.put])
    have final:=frame.trans endF
    exact ⟨2+i,d,by unfold NativePersistentLCS.work;omega,.seq launch body,ans,final.inp,final.out,final.mem⟩
  · have cmp:=native_persistent_literal_slice_equal.1.2
    dsimp only [NativePersistentLCS.program,NativePersistentLCS.loop,NativePersistentLCS.step,afterProbe,stage,assigns,Cmd.room,Expr.need]
    (repeat' first | exact cmp | apply And.intro) <;>decide

private theorem physicalL (h:NativePersistentLCS.Natural):NativePersistentLCS.Physical:=by
  intro σ w q da db ta tb l r N name inv a b rs s ql cap df ef cf nf al br data inp wide P η pc c atPC code start
  obtain ⟨i,z,bound,run,ok,ip,ot,keep⟩:=h.1 _ _ _ _ _ _ _ _ _ name inv a b rs s ql cap df ef cf nf al br data inp
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativePersistentLCS.program h.2 σ w wide s z i run P η pc c atPC code start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 22 (by left;decide)).trans ok,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun k ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem k ext).trans ((keep k nr rg).trans (start.mem k ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativePersistentLCS.Natural ∧ NativePersistentLCS.Physical := by
  exact ⟨natural,physicalL natural⟩
