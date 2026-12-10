-- Prove2me | solution 1 for DynApproxIdx.Main.native_catalog_row_binary_search
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T08:11:31.389388+00:00
-- url     : https://prove2.me/submissions/e1777519-841e-4f76-9ecd-a7f68127b9d5

import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_c0.hex_80.Thm_DynApproxIdx_Main_native_multi_piece_catalog_comparison
import Theorems.hex_75.hex_4b.Thm_DynApproxIdx_Main_native_errata_terminal_binary_search
import Definitions.hex_b0.hex_87.Def_DynApproxIdx_Main_NativeCatalogLookup
import Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeAnchorKeyCompare
open DynApproxIdx.Main.TerminalPrefixSearch
open DynApproxIdx.Main.CatalogComparisonTrace
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeLiteralSliceEqual
open DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.FixedScaleController

open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRopePrefix
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open DynApproxIdx.Main.NativeTerminalBisect DynApproxIdx.Main.NativeCatalogLookup
private theorem regFrame {R B top m m' p} (a : Bin) (ok : placed B R top m p a)
    (heap : ∀j,128≤j → j<top → m' j=m j) : placed B R top m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,cap,vals,fit⟩:=ok
    refine ⟨lo,cap,?_,fit⟩
    intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),heap (p+5) (by omega) (by omega),heap (p+6) (by omega) (by omega)];exact vals i
  | fork ar a b ia ib =>
    obtain ⟨lo,cap,vals,ha,hb⟩:=ok
    have hl := heap (p+5) (by omega) (by omega)
    have hr := heap (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,?_,?_⟩
    · intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),hl,hr];exact vals i
    · rw [hl];exact ia ha
    · rw [hr];exact ib hb
private theorem transfer {R q:ℕ} {a:Document} {m m':ℕ→ℕ} (rep:Source R q a m) (frame:∀j,128 ≤ j → j<q → m' j=m j):Source R q a m':=by
  obtain ⟨rt,low,hi,tp,ln,small,inv,tree⟩:=rep
  refine ⟨rt,low,hi,tp,ln,small,?_,?_⟩
  · intro j x had
    have idx:j<a.names.length:=(List.getElem?_eq_some_iff.mp had).choose
    exact (frame _ (by omega) (by omega)).trans (inv j x had)
  · intro nonempty;obtain ⟨t,sz,spell,placed⟩:=tree nonempty
    exact ⟨t,sz,spell,regFrame t placed (fun j lo up=>frame j lo (up.trans_le tp))⟩
private abbrev W:=List ParseSymbol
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
    exact (keep _ (by simp [FixedScaleController.rowAddress];omega) (by simp [FixedScaleController.rowAddress];omega)).trans (ok.entry j)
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
private theorem highScratch {j:ℕ} (lo:128 ≤ j):j∉NativeCatalogProbes.scratch:=by
  simp [NativeCatalogProbes.scratch,NativeCatalogSlice.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
private abbrev Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):=e.eval s.mem=x ∧ e.small R s.mem
private theorem vreg {R:ℕ} (s:NatState) (r v:ℕ) (small:r<64) (eq:s.mem r=v) (fit:v<R):Value R s (reg r) v:=⟨eq,Or.inl small,eq ▸ fit⟩
private theorem vlit {R:ℕ} (s:NatState) (v:ℕ) (fit:v<R):Value R s (.lit v) v:=⟨rfl,fit⟩
private theorem vbin {R:ℕ} {s:NatState} (op:RangeTree.RAM.Op) {e f:Expr} {x y:ℕ} (h:Value R s e x) (g:Value R s f y):Value R s (.bin op e f) (op.nat x y):=by
  exact ⟨by change op.nat (e.eval s.mem) (f.eval s.mem)=_;rw [h.1,g.1],h.2,g.2⟩
private theorem wholeRoom (back strict:Bool):(NativeRopePrefix.run back strict).room:=by
  have raw:=native_raw_symbol_at_ordinal.2.2
  have fwd:=native_persistent_bounded_lce.1.2
  have rev:=native_persistent_bounded_lcs.1.2
  have prob:(probe back strict).room:=by
    cases back <;>cases strict <;>
      dsimp only [probe,loadPair,prefixCmp,NativeAnchorKeyCompare.finish,decideLetters,readRaw,ix,NativeAnchorKeyCompare.field,cmds,Bool.false_eq_true,if_false,if_true,Cmd.room,Expr.need] <;>
        (repeat' first | exact raw | exact fwd | exact rev | apply And.intro | exact True.intro | decide)
  have pick:(checkPair back strict).room:=by
    dsimp only [checkPair,selectPair,consume,NativeRopePrefix.advance,stop,NativeRopePrefix.put,value,slot,NativeAnchorKeyCompare.field,cmds,Cmd.room,Expr.need]
    repeat' first | exact prob | apply And.intro | exact True.intro | decide
  cases strict <;>
    dsimp only [NativeRopePrefix.run,NativeRopePrefix.init,iterate,stop,NativeRopePrefix.put,value,slot,cmds,Cmd.room,Expr.need,Bool.false_eq_true,if_false,if_true] <;>
      (repeat' first | exact pick | apply And.intro | exact True.intro | decide)
private def params (g q j:ℕ):Prop :=
  (128 ≤ j ∧ j<q) ∨ j=6 ∨ j=18 ∨ j=31 ∨ j=37 ∨ j=g+0 ∨ j=g+1 ∨ j=g+11 ∨ j=g+12
private def Same (g q:ℕ) (s t:NatState):Prop:=∀j,params g q j → t.mem j=s.mem j
private theorem sameStable {g q:ℕ} (lo:128 ≤ g) (orig:NatState):Stable (Same g q orig):=by
  intro s ok r lb hb v j hj
  unfold params at hj
  simpa [NatState.put,Function.update_of_ne (by omega : j≠r)] using ok j hj
private theorem addrVal {R g:ℕ} {s:NatState} (ptr:s.mem 6=g) (big:128 ≤ g) (sm:g<R) (j:ℕ) (hj:j<R):Value R s (slot j) (g+j):=
  vbin .add (vreg s 6 _ (by decide) ptr sm) (vlit _ _ hj)
private theorem deref {R:ℕ} {s:NatState} {e:Expr} {p v:ℕ} (a:Value R s e p) (lo:128 ≤ p) (read:s.mem p=v) (fit:v<R):Value R s (.load e) v:=by
  have eq:s.mem (e.eval s.mem)=v:=by rw [a.1,read]
  exact ⟨eq,a.2,Or.inr (a.1 ▸ (by omega)),eq ▸ fit⟩
private theorem putValue {R g:ℕ} {s:NatState} (ptr:s.mem 6=g) (big:128 ≤ g) (sm:g<R) (j:ℕ) (hj:j<R)
    {e:Expr} {v:ℕ} (val:Value R s e v):BEval R (NativeRopePrefix.put j e) s 1 (s.put (g+j) v):=by
  have adr:=addrVal ptr big sm j hj
  change BEval _ _ _ _ (s.put (g+j) v);rw [←adr.1,←val.1]
  exact .store adr.2 (Or.inr (adr.1 ▸ (by omega))) val.2
private theorem loadKeyRun {R g q d i base count:ℕ} {s:NatState} (ql:128 ≤ q) (gt:q ≤ g) (gf:g+12<R)
    (dl:128 ≤ d) (dhigh:d+2*i+1<q) (ptr:s.mem 6=g) (slot12:s.mem (g+12)=d) (ord:s.mem 62=i)
    (fbase:base<R) (fcount:count<R) (a:s.mem (d+2*i+0)=base) (b:s.mem (d+2*i+1)=count):
    ∃t,BEval R loadKey s 2 t ∧ t.mem (g+2)=base ∧ t.mem (g+3)=count ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,j≠g+2 → j≠g+3 → t.mem j=s.mem j:=by
  let u:=s.put (g+2) base
  let v:=u.put (g+3) count
  have load {t:NatState} (p:t.mem 6=g) (dir:t.mem (g+12)=d) (ix:t.mem 62=i) (j:ℕ) (fit:j<R):
      Value R t (rowAddress j) (d+2*i+j):=by
    have directory:=deref (addrVal p (by omega) (by omega) 12 (by omega : 12<R)) (by omega) dir (by omega)
    have cur:=vreg t 62 i (by decide) ix (by omega : i<R)
    exact vbin .add (vbin .add directory (vbin .mul (vlit _ 2 (by omega)) cur)) (vlit _ j fit)
  have f:=putValue ptr (by omega) (by omega) 2 (by omega) (deref (load ptr slot12 ord 0 (by omega)) (by omega) a fbase)
  have up:u.mem 6=g:=by simpa [u,NatState.put,Function.update_of_ne (by omega : 6≠g+2)] using ptr
  have ud:u.mem (g+12)=d:=by simpa [u,NatState.put,Function.update_of_ne (by omega : g+12≠g+2)] using slot12
  have ui:u.mem 62=i:=by simpa [u,NatState.put,Function.update_of_ne (by omega : 62≠g+2)] using ord
  have ub:u.mem (d+2*i+1)=count:=by simpa [u,NatState.put,Function.update_of_ne (by omega : d+2*i+1≠g+2)] using b
  have f':=putValue up (by omega) (by omega) 3 (by omega) (deref (load up ud ui 1 (by omega)) (by omega) ub fcount)
  exact ⟨v,.seq f (.seq f' (.skip _)),by simp [v,u,NatState.put,Function.update_of_ne (by omega : g+2≠g+3)],by simp [v,NatState.put],
    rfl,rfl,fun j h1 h2=>by simp [v,u,NatState.put,Function.update_of_ne h1,Function.update_of_ne h2]⟩
private theorem liftCatalog {R q base} {back:Bool} {xs:List Slice} {s t:NatState}
    (c:Catalog back R q base xs s.mem) (f:∀j,128 ≤ j → j<q → t.mem j=s.mem j):Catalog back R q base xs t.mem:=by
  refine ⟨c.low,c.extent,?_,c.fit,c.valid,fun x hx=>transfer (c.text x hx) f⟩
  intro i x eq j hj
  have lim:i<xs.length:=(List.getElem?_eq_some_iff.mp eq).choose
  exact (f _ (by have:=c.low;omega) (by have:=c.extent;omega)).trans (c.record _ _ eq j hj)
private theorem staticSaved {g h q j:ℕ} (ql:128 ≤ q) (ws:q+19 ≤ g) (hd:q+19 ≤ h) (apart:g+13 ≤ h ∨ h+6 ≤ g)
    (hj:params g q j) (notArg:j≠g+0 ∧ j≠g+1 ∧ j≠g+11):saved g h q j:=by
  rcases hj with ⟨lb,ub⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨highScratch lb,by simp;omega,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  all_goals first | contradiction | exact ⟨by decide,by decide,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩ | exact ⟨highScratch (by omega),by simp;omega,Or.inr (by omega),by omega,Or.inr (by omega)⟩ | omega
theorem solution (back strict:Bool) (ps:List Slice) (rows:List Row) (g h q σ ba dir bound maxParts depth lo width:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+12<cap σ)
    (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+13 ≤ h ∨ h+6 ≤ g) (dl:128 ≤ dir) (dh:dir+2*rows.length ≤ q)
    (ph:s.mem 31=h) (dep:s.mem 18=depth) (scratchptr:s.mem 37=q) (size:depth<cap σ)
    (ca:Catalog back (cap σ) q ba ps s.mem) (index:rowsAt dir rows s.mem)
    (keys:∀r∈rows,Catalog back (cap σ) q r.base r.parts s.mem ∧ r.parts.length ≤ maxParts)
    (dirs:∀r∈rows,∀x∈ps,∀y∈r.parts,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory
      (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
      ∀u ≤ x.size,∀v ≤ y.size,NativeCatalogProbes.work x y u v rs+12 ≤ bound)
    (pointer:s.mem 6=g) (pa:s.mem (g+0)=ba) (pn:s.mem (g+1)=ps.length)
    (len:s.mem (g+11)=(NativeRopePrefix.word back ps).length) (lengthFit:(NativeRopePrefix.word back ps).length<cap σ)
    (table:s.mem (g+12)=dir) (low:s.mem 60=lo) (widthReg:s.mem 61=width) (edge:lo+width ≤ rows.length):
    let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (width+1)) lo width (depthQuery strict back ps rows)
    ∃n v,BEval (cap σ) (search back strict) s n v ∧ n ≤ 1+(24+(bound+4)*(ps.length+maxParts))*ans.2.length ∧ ans.2.length ≤ Nat.clog 2 (width+1) ∧
      v.mem 60=ans.1 ∧ v.mem 61=0 ∧ v.input=s.input ∧ v.output=s.output ∧ (∀j,untouched g h q j → v.mem j=s.mem j) ∧
      (∀i,i=0 ∨ i=1 ∨ i=11 ∨ i=12 → v.mem (g+i)=s.mem (g+i)) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((search back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((search back strict).emit.code pc) →
        Matches s (RAM.view st) → ∃ j,j ≤ ((search back strict).emit.size+2)*n ∧ (DynBrooks.run P ω st j).pc=pc+(search back strict).emit.size ∧
          Matches v (RAM.view (DynBrooks.run P ω st j)) ∧ (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧
          ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i := by
  intro ans
  let cost:=18+(bound+4)*(ps.length+maxParts)
  have sizeRows:rows.length<cap σ:=by omega
  have oracle:Comparator (cap σ) cost rows.length (Same g q s) (untouched g h q) (depthQuery strict back ps rows) (compareRow back strict):=by
    intro u old inside
    let i:=u.mem 62
    let r:=rows[i]'inside
    have haveRow:rows[i]?=some r:=List.getElem?_eq_getElem inside
    have member:=List.mem_of_getElem? haveRow
    obtain ⟨cb,num⟩:=keys r member
    have pr:u.mem 6=g:=(old 6 (by simp [params])).trans pointer
    have directory:u.mem (g+12)=dir:=(old _ (by simp [params])).trans table
    have readOff (j:ℕ) (bound:j<2):u.mem (dir+2*i+j)=s.mem (dir+2*i+j):=old _ (Or.inl ⟨by omega,by dsimp [i];omega⟩)
    obtain ⟨ha,hb⟩:=index _ _ haveRow
    obtain ⟨z,load_,zbase,zcount,zin,zout,keep⟩:=loadKeyRun ql (by omega) gf dl (by change dir+2*u.mem 62+1<q;omega) pr directory (rfl : u.mem 62=i)
      (by have:=cb.extent;omega) (by have:=cb.extent;omega) ((readOff _ (by decide)).trans ha) ((readOff _ (by decide)).trans hb)
    have paramsZ:Same g q s z:=by
      intro j hj;have cases_:=hj;unfold params at cases_
      exact (keep _ (by omega) (by omega)).trans (old _ hj)
    have heap (j:ℕ) (lb:128 ≤ j) (ub:j<q):z.mem j=s.mem j:=paramsZ _ (Or.inl ⟨lb,ub⟩)
    have dirZ:∀x∈ps,∀y∈r.parts,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv z.mem x.directory y.directory
        (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
        ∀a ≤ x.size,∀b ≤ y.size,NativeCatalogProbes.work x y a b rs+12 ≤ bound:=by
      intro x hx y hy;obtain ⟨rs,l,d,time⟩:=dirs r member x hx y hy
      exact ⟨rs,l,transDirectory _ _ _ _ _ d heap,time⟩
    obtain ⟨n,t,comparison,time,_,bit,tin,tout,frame,args,_⟩:=native_multi_piece_catalog_comparison back strict ps r.parts g h q σ ba r.base bound depth name inv z
      ql workspace (by omega) header hf (by omega) ((paramsZ _ (by simp [params])).trans ph) ((paramsZ _ (by simp [params])).trans dep)
      ((paramsZ _ (by simp [params])).trans scratchptr) size (liftCatalog ca heap) (liftCatalog cb heap) dirZ
      ((paramsZ _ (by simp [params])).trans pointer) ((paramsZ _ (by simp [params])).trans pa) ((paramsZ _ (by simp [params])).trans pn) zbase zcount
      ((paramsZ _ (by simp [params])).trans len) lengthFit
    have same:Same g q s t:=by
      intro j hj
      by_cases one:j=g+0 ∨ j=g+1 ∨ j=g+11
      · rcases one with h0|h1|h11
        · rw [h0];exact (args 0 (by decide)).trans (paramsZ _ (by simp [params]))
        · rw [h1];exact (args 1 (by decide)).trans (paramsZ _ (by simp [params]))
        · rw [h11];exact (args 11 (by decide)).trans (paramsZ _ (by simp [params]))
      · exact (frame _ (staticSaved ql workspace header apart hj (by tauto))).trans (paramsZ _ hj)
    have outcome:depthQuery strict back ps rows i=testKey strict (NativeRopePrefix.word back ps) (NativeRopePrefix.word back r.parts):=by
      simp only [depthQuery,TerminalPrefixSearch.test,List.getElem?_map,haveRow,Option.map_some,Option.getD_some,rowWord,testKey]
      cases TerminalPrefixSearch.keyCmp (NativeRopePrefix.word back ps) (NativeRopePrefix.word back r.parts) <;>rfl
    have expense:=Nat.mul_le_mul_left (bound+4) (Nat.add_le_add_left num ps.length)
    refine ⟨_,t,.seq load_ comparison,by dsimp [cost];omega,same,by change t.mem 22=(if depthQuery strict back ps rows i then 1 else 0);rw [outcome];exact bit,?_,tin.trans zin,tout.trans zout,?_⟩
    · intro j lb ub
      have untouched_:saved g h q j:=by
        interval_cases j <;>exact ⟨by decide,by decide,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
      exact (frame _ untouched_).trans (keep _ (by omega) (by omega))
    · intro j hj
      have away:=hj.1.2.2.1
      exact (frame _ hj.1).trans (keep _ (by omega) (by omega))
  have room:(compareRow back strict).room:=by
    refine ⟨?_,wholeRoom back strict⟩
    dsimp only [loadKey,NativeCatalogLookup.rowAddress,NativeRopePrefix.put,slot,value,cmds,Cmd.room,Expr.need]
    repeat' first | apply And.intro | exact True.intro | decide
  obtain ⟨n,v,path,time,count,state,dest,zero,vin,vout,frame,linked⟩:=native_errata_terminal_binary_search σ cost rows.length lo width
    (Same g q s) (untouched g h q) _ (compareRow back strict) s (sameStable (by omega) s) (fun _ hj=>hj.2) oracle (fun _ _=>rfl) room sizeRows low widthReg edge
  have eq:cost+6=24+(bound+4)*(ps.length+maxParts):=by dsimp [cost];omega
  exact ⟨n,v,path,eq ▸ time,count,dest,zero,vin,vout,frame,fun i hi=>state _ (by unfold params;omega),linked⟩
