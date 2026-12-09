-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_replacement_tree
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:19:38.329403+00:00
-- url     : https://prove2.me/submissions/3c86422c-f84e-4696-9b77-f1dc6256a061

import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree
import Theorems.hex_be.hex_ac.Thm_DynApproxIdx_Main_native_splice_source_provenance
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_6c.hex_00.Thm_DynApproxIdx_Main_measured_sequence_relabelling

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeReplacementTree RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)
namespace ReplacementArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end ReplacementArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact ReplacementArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (ReplacementArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem sameRoots {B R top m m' p} (t : Bin) (ok : placed B R top m p t)
    (eq : ∀j,128 ≤ j → j<top → m' j=m j) : SignatureProvenance.roots m' p t=SignatureProvenance.roots m p t := by
  induction t generalizing p with
  | tip k id => rfl
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,_,ha,hb⟩:=ok
    simp only [SignatureProvenance.roots,eq (p+5) (by omega) (by omega),eq (p+6) (by omega) (by omega),ia ha,ib hb]
private theorem sameSet {B R top} (x : Table) (s d : NatState) {r v : ℕ} (ok : optionPlaced B R top s r x)
    (ptr : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : SignatureProvenance.optional d v x=SignatureProvenance.optional s r x := by
  cases x with
  | none=>rfl
  | some t=>simp only [SignatureProvenance.optional,ptr];exact sameRoots _ ok heap
private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev seqOK := measured_sequence_splice Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem honest (e : Entry) : Sound orderOps (some (tip orderOps e)) := by rintro x h;obtain rfl:=Option.mem_some_iff.mp h;exact .leaf e
private theorem prependOK (e : Entry) (t : Table) (ok : Sound orderOps t) : Sound orderOps (NativeReplacementTree.prepend e t) ∧
    flatten (NativeReplacementTree.prepend e t)=e::flatten t := by
  obtain ⟨s,h⟩:=seqOK.1 t _ 0 0 ok (honest e)
  exact ⟨s,by simpa [NativeReplacementTree.prepend,flatten,tip,Tree.contents] using h⟩
private theorem cachedCount (x : Table) (ok : Sound orderOps x) : optCount x=(flatten x).length := by
  cases x with
  | none=>rfl
  | some t=>simpa [optCount,flatten] using (seqOK.2 t.height t (ok t (by simp))).2.2.1
private theorem buildOK (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) : Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) := by
  induction rs with
  | nil=>exact ⟨(by intro t h;cases h),rfl⟩
  | cons r rs ih=>obtain ⟨ok,flat⟩:=prependOK (entry w side r) _ ih.1;exact ⟨ok,flat.trans (congrArg (entry w side r :: ·) ih.2)⟩
private theorem noReg (j : ℕ) (big : 128 ≤ j) : j∉regs := by simp [regs,spliceRegisters,splitRegisters,joinWorkRegs];omega
private theorem minLog (N : ℕ) : 1 ≤ (logBound N)^2 := by have : 0<logBound N := Nat.zero_lt_succ _;exact Nat.succ_le_of_lt (pow_pos this _)
private theorem rowLength (w : ℕ→ℕ) (r : Row) : (rowWords w r).length=6 := by
  obtain ⟨i,id⟩:=r;cases i with
  | keep x=>rfl
  | make k=>cases k <;> rfl
private theorem bufLength (w : ℕ→ℕ) (rs : List Row) : (buffer w rs).length=6*rs.length := by
  induction rs with
  | nil=>rfl
  | cons a xs ih=>change (rowWords w a++buffer w xs).length=_;rw [List.length_append,rowLength,ih,List.length_cons];omega
private def opcode (r : Row) := match r.1 with | .keep _=>3 | .make (.letter _)=>0 | .make (.power ..)=>1 | .make (.pair ..)=>2
private theorem slot {w m p} (r : Row) (atRow : wordsAt m p (rowWords w r)) :
    m (p+0)=opcode r ∧ m (p+5)=r.2 ∧
    (opcode r=1 → m (p+2)=arity r ∧ m (p+3)=unitWidth w r) ∧ (opcode r≠1 → arity r=1 ∧ m (p+4)=unitWidth w r) := by
  have atI (i : ℕ) (hi : i<6) := atRow i (by rwa [rowLength])
  obtain ⟨i,id⟩:=r;cases i with
  | keep x=>exact ⟨atI 0 (by decide),atI 5 (by decide),fun h=>by simp [opcode] at h,fun _=>⟨rfl,atI 4 (by decide)⟩⟩
  | make k=>cases k with
    | letter x=>exact ⟨atI 0 (by decide),atI 5 (by decide),fun h=>by simp [opcode] at h,fun _=>⟨rfl,atI 4 (by decide)⟩⟩
    | power x n=>exact ⟨atI 0 (by decide),atI 5 (by decide),fun _=>⟨atI 2 (by decide),atI 3 (by decide)⟩,fun h=>False.elim (h rfl)⟩
    | pair x y=>exact ⟨atI 0 (by decide),atI 5 (by decide),fun h=>by simp [opcode] at h,fun _=>⟨rfl,atI 4 (by decide)⟩⟩
private theorem opBound (r : Row) : opcode r ≤ 3 := by obtain ⟨i,n⟩:=r;cases i with | keep x=>simp [opcode] | make k=>cases k <;> simp [opcode]
private theorem keyParts (w : ℕ→ℕ) (side : ℕ→Bool) (r : Row) : parts (entry w side r).1=((if side r.2 then 1 else 0)+1,arity r,unitWidth w r) := by
  cases h : side r.2 <;> simp [entry,h,parts]
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x := ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by rw [←ok.1];exact .set ok.2
namespace ReplacementLeaf
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _
theorem checked (R B top n : ℕ) (k : Key) (s : NatState) (big : 128 ≤ top)
    (space : top+13<R) (nf : n+1<R) (bf : B<R) (kb : below B k)
    (dst : s.mem 6=top) (tag : s.mem 7=(parts k).1) (arg : s.mem 8=(parts k).2.1)
    (arg2 : s.mem 9=(parts k).2.2) (name : s.mem 10=n) : Built B R top leafCmd s (.tip k n) := by
  obtain ⟨ft,fa,fb⟩ := kb
  have regOK (i : ℕ) (lo : i<64) (bound : s.mem i<R) : SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem :=
    ⟨by change i<top;omega,Or.inl lo,bound⟩
  have valid : ∀ e∈leafFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e h
    simp only [leafFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst e
    all_goals first | apply regOK _ (by decide) (by omega) | exact ⟨trivial,by change 0<R;omega⟩ | exact ⟨trivial,by change 1<R;omega⟩
  obtain ⟨t,run,hin,hout,write⟩ := emit_run R top 6 0 leafFields s (by decide) dst big space valid
  have values : leafFields.map (Expr.eval s.mem)=(Bin.tip k n).fields 0 0 := by
    simp [leafFields,Bin.fields,Bin.raw,Bin.height,Shape.last,Shape.entries,Expr.eval,tag,arg,arg2,name]
  simp only [Nat.add_zero,values] at write
  have len : ((Bin.tip k n).fields 0 0).length=13 := by rfl
  have row (i : Fin 13) : t.mem (top+i)=((Bin.tip k n).fields 0 0)[i.val]! := by
    have lim : i.val < ((Bin.tip k n).fields 0 0).length := by simp [len]
    simp [write,extend,lim]
  have tl : t.mem (top+5)=0 := row 5
  have tr : t.mem (top+6)=0 := row 6
  refine ⟨t,run,hin,hout,⟨big,by omega,?_,⟨ft,fa,fb⟩,nf⟩,?_⟩
  · rw [tl,tr];exact row
  · intro i hi;rw [write];rcases hi with lo|hi
    · simp [extend,show ¬(top≤ i) by omega]
    · simp [extend,show top≤ i by omega,List.getElem?_eq_none (by omega : ((Bin.tip k n).fields 0 0).length ≤ i-top)]
end ReplacementLeaf
private theorem loadRun {R B p bitBase} (w : ℕ→ℕ) (side : ℕ→Bool) (r : Row) (s : NatState)
    (pl : 128 ≤ p) (pc : p+6<R) (bl : 128 ≤ bitBase) (bs : bitBase<R) (bf : B<R)
    (ready : readyAt R B bitBase w side r) (src : s.mem 57=p) (bits : s.mem 46=bitBase)
    (bit : s.mem (bitBase+r.2)=if side r.2 then 1 else 0) (row : wordsAt s.mem p (rowWords w r)) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 6 ∧ BEval R loadToken s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 7=(parts (entry w side r).1).1 ∧ d.mem 8=(parts (entry w side r).1).2.1 ∧ d.mem 9=(parts (entry w side r).1).2.2 ∧
      d.mem 10=r.2 ∧ ∀j,(j<7 ∨ 10<j) → d.mem j=s.mem j := by
  obtain ⟨keyBound,idSafe,cellSafe⟩:=ready
  change (parts (entry w side r).1).1<B ∧ (parts (entry w side r).1).2.1<B ∧ (parts (entry w side r).1).2.2<B at keyBound
  rw [keyParts] at keyBound ⊢
  rcases keyBound with ⟨keyTag,arityCap,widthCap⟩
  change arity r<B at arityCap
  change unitWidth w r<B at widthCap
  obtain ⟨tag,id,runs,other⟩:=slot r row
  let flag:=if side r.2 then 1 else 0
  let t:=s.put 10 r.2
  let u:=t.put 7 (flag+1)
  let v:=u.put 8 (arity r)
  let d:=v.put 9 (unitWidth w r)
  have t10 : t.mem 10=r.2 := by simp [t,NatState.put]
  have t46 : t.mem 46=bitBase := by simp [t,NatState.put,bits]
  have tb : t.mem (bitBase+r.2)=flag := by change Function.update s.mem 10 r.2 (bitBase+r.2)=flag;rw [Function.update_of_ne (by omega : bitBase+r.2≠10)];exact bit
  have tVal:=setV 10 (vc (R:=R) s 57 5 p r.2 (by decide) src pl (by omega) id (by omega))
  have valBit : Value R t (.load (reg 46+reg 10)+1) (flag+1) := by
    have flagCap : flag<R := by change (if side r.2 then 1 else 0)<R;split <;> omega
    refine ⟨by change t.mem (t.mem 46+t.mem 10)+1=flag+1;rw [t46,t10,tb],⟨⟨(vr t 46 (by decide) t46 bs).2,(vr t 10 (by decide) t10 (by omega)).2⟩,Or.inr ?_,?_⟩,(lit t (by omega : 1<R)).2⟩
    · change 128 ≤ t.mem 46+t.mem 10;omega
    · change t.mem (t.mem 46+t.mem 10)<R;rw [t46,t10,tb];exact flagCap
  have flagSet:=setV 7 valBit
  have heap (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := by simp [u,t,NatState.put,Function.update_of_ne (by omega : j≠7),Function.update_of_ne (by omega : j≠10)]
  have vheap (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j := by change Function.update u.mem 8 _ j=s.mem j;rw [Function.update_of_ne (by omega : j≠8),heap _ lo]
  have u57 : u.mem 57=p := by simp [u,t,NatState.put,src]
  have v57 : v.mem 57=p := by simp [v,NatState.put,u57]
  have tagCap:=opBound r
  have header:=vc (R:=R) u 57 0 p (opcode r) (by decide) u57 pl (by omega) ((heap _ (by omega)).trans tag) (by omega)
  have z1:=lit u (by omega : 1<R)
  have z2:=lit u (by omega : 2<R)
  have normal (h : opcode r≠1) : BEval R loadNormal u 2 d := by
    obtain ⟨ar,raw⟩:=other h
    have left : BEval R (.set 8 1) u 1 v := by change BEval _ _ _ _ (u.put 8 (arity r));rw [ar];exact setV 8 z1
    exact .seq left (setV 9 (vc v 57 4 p _ (by decide) v57 pl (by omega) ((vheap _ (by omega)).trans raw) (by omega)))
  have power (h : opcode r=1) : BEval R loadPower u 2 d := by
    obtain ⟨ar,raw⟩:=runs h
    exact .seq (setV 8 (vc u 57 2 p _ (by decide) u57 pl (by omega) ((heap _ (by omega)).trans ar) (by omega)))
      (setV 9 (vc v 57 3 p _ (by decide) v57 pl (by omega) ((vheap _ (by omega)).trans raw) (by omega)))
  have shape : ∃k ≤ 4, BEval R loadShape u k d := by
    by_cases low : opcode r<1
    · exact ⟨3,by decide,.yes ⟨header.2,z1.2⟩ (by rw [header.1];exact low) (normal (by omega))⟩
    by_cases mid : opcode r<2
    · exact ⟨4,by decide,.no ⟨header.2,z1.2⟩ (by rw [header.1];change 1 ≤ opcode r;omega) (.yes ⟨header.2,z2.2⟩ (by rw [header.1];exact mid) (power (by omega)))⟩
    · exact ⟨4,by decide,.no ⟨header.2,z1.2⟩ (by rw [header.1];change 1 ≤ opcode r;omega) (.no ⟨header.2,z2.2⟩ (by rw [header.1];change 2 ≤ opcode r;omega) (normal (by omega)))⟩
  obtain ⟨k,kh,run⟩:=shape
  refine ⟨1+(1+k),d,by omega,.seq tVal (.seq flagSet run),rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [d,v,u,NatState.put,flag]
  · simp [d,v,NatState.put]
  · simp [d,NatState.put]
  · simp [d,v,u,t,NatState.put]
  · intro j low;simp [d,v,u,t,NatState.put,Function.update_of_ne (by omega : j≠7),Function.update_of_ne (by omega : j≠8),Function.update_of_ne (by omega : j≠9),Function.update_of_ne (by omega : j≠10)]
private theorem stepBound {N} (x : Table) (e : Entry) (good : Sound orderOps x) (count : optCount x ≤ N) :
    let leaf:=some (tip orderOps e)
    13+spliceWords x leaf 0 0 ≤ wordsPerRow N ∧ 26+spliceTicks x leaf 0 0 ≤ ticksPerRow N-2 := by
  obtain ⟨words,ticks⟩:=native_ordered_sequence_splice.2 x (some (tip orderOps e)) 0 0 good (honest e)
  change spliceWords _ _ _ _ ≤ 1100*(Nat.log 2 (optCount x+1+1)+1)^2 at words
  change spliceTicks _ _ _ _ ≤ 1700*(Nat.log 2 (optCount x+1+1)+1)^2 at ticks
  have log : Nat.log 2 (optCount x+1+1)+1 ≤ logBound N := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have sq := Nat.pow_le_pow_left log 2
  have positive:=minLog N
  unfold wordsPerRow ticksPerRow;omega
private theorem added {R B lo top p bitBase N} (w : ℕ→ℕ) (side : ℕ→Bool) (r : Row) (x : Table) (s : NatState)
    (rootLo : 128 ≤ top) (start : lo ≤ top) (room : top+wordsPerRow N<R) (bf : B<R) (Ncap : N+2<R) (count : optCount x ≤ N)
    (pl : 128 ≤ p) (pc : p+6<R) (bl : 128 ≤ bitBase) (bs : bitBase<R) (ready : readyAt R B bitBase w side r)
    (mem6 : s.mem 6=top) (src : s.mem 57=p) (bits : s.mem 46=bitBase) (bit : s.mem (bitBase+r.2)=if side r.2 then 1 else 0)
    (row : wordsAt s.mem p (rowWords w r)) (good : Sound orderOps x) (root : optionPlaced B R top s 50 x) (owned : fresh lo s 50 x) :
    ∃ (cost words : ℕ) (d : NatState),cost+2 ≤ ticksPerRow N ∧ words ≤ wordsPerRow N ∧ BEval R addToken s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 57=p ∧
      optionPlaced B R (top+words) d 50 (NativeReplacementTree.prepend (entry w side r) x) ∧ fresh lo d 50 (NativeReplacementTree.prepend (entry w side r) x) ∧
      ∀j,j∉regs → (j<top ∨ top+words ≤ j) → d.mem j=s.mem j := by
  let e:=entry w side r
  let one:=some (tip orderOps e)
  have lim:=stepBound x e good count
  change 13+spliceWords x one 0 0 ≤ wordsPerRow N ∧ 26+spliceTicks x one 0 0 ≤ ticksPerRow N-2 at lim
  obtain ⟨lk,t,lkh,load,ti,to',t7,t8,t9,t10,tf⟩:=loadRun w side r s pl pc bl bs bf ready src bits bit row
  have t6:=(tf 6 (Or.inl (by decide))).trans mem6
  have lc:= ReplacementLeaf.checked R B top r.2 e.1 t rootLo (by omega) ready.2.1 bf ready.1 t6 t7 t8 t9 t10
  obtain ⟨u,leaf,ui,uo,place,uf⟩:=lc
  have u6:=(uf 6 (Or.inl (by omega))).trans t6
  let u1:=u.put 51 top
  let u2:=u1.put 6 (top+13)
  let u3:=u2.put 52 0
  let v:=u3.put 53 0
  have u16 : u1.mem 6=top := by simp [u1,NatState.put,u6]
  have v6 : v.mem 6=top+13 := by simp [v,u3,u2,NatState.put]
  have startLeaf : v.mem 51=top := by simp [v,u3,u2,u1,NatState.put]
  have keep (j : ℕ) (a6 : j≠6) (a51 : j≠51) (a52 : j≠52) (a53 : j≠53) : v.mem j=u.mem j := by
    simp [v,u3,u2,u1,NatState.put,Function.update_of_ne a6,Function.update_of_ne a51,Function.update_of_ne a52,Function.update_of_ne a53]
  have heap (j : ℕ) (jl : 128 ≤ j) (jh : j<top) : v.mem j=s.mem j :=
    (keep j (by omega) (by omega) (by omega) (by omega)).trans ((uf j (Or.inl jh)).trans (tf j (Or.inr (by omega))))
  have v50 : v.mem 50=s.mem 50 := (keep 50 (by decide) (by decide) (by decide) (by decide)).trans ((uf 50 (Or.inl (by omega))).trans (tf 50 (Or.inr (by decide))))
  have born : optionPlaced B R (top+13) v 51 one := by
    change placed B R (top+13) v.mem (v.mem 51) (Bin.tip e.1 r.2)
    rw [startLeaf];exact ReplacementArena.monotonePlaced _ place le_rfl (fun j jl _=>keep j (by omega) (by omega) (by omega) (by omega))
  have prior:=optTransport x s v 50 50 root (by omega : top ≤ top+13) v50 heap
  have joinCount : optCount x+optCount one<R := by change optCount x+1<R;omega
  obtain ⟨jk,jw,h,jkh,jwh,join,hi,ho,h6,h54,origin,fr⟩:=native_splice_source_provenance R B (top+13) 0 0 x one v bf (by omega) (by omega)
    joinCount (by omega) (by omega) good (honest e) v6 (by simp [v,u3,NatState.put]) (by simp [v,NatState.put]) prior born
  let d:=h.put 50 (h.mem 54)
  have d50 : d.mem 50=h.mem 54 := by simp [d,NatState.put]
  have df (j : ℕ) (nj : j≠50) : d.mem j=h.mem j := by simp [d,NatState.put,Function.update_of_ne nj]
  have rootFit := optFits _ h 54 h54 (by omega)
  have total : top+(13+jw)=top+13+jw := by omega
  have outputRoot := optTransport _ h d 54 50 h54 le_rfl d50 (fun j jl _=>df j (by omega))
  have outputSet := sameSet _ h d h54 d50 (fun j jl _=>df j (by omega))
  have prevSet := sameSet x s v root v50 heap
  have ownedOut : fresh lo d 50 (NativeReplacementTree.prepend e x) := by
    intro j hj;change j∈SignatureProvenance.optional d 50 (splice orderOps x 0 0 one) at hj;rw [outputSet] at hj
    by_cases old : j<top+13
    · rcases Finset.mem_union.mp (origin _ hj old) with prev | newLeaf
      · rw [prevSet] at prev;exact owned _ prev
      · change j∈({v.mem 51} : Finset ℕ) at newLeaf
        rw [Finset.mem_singleton,startLeaf] at newLeaf;omega
    · omega
  have p1:=setV 51 (vr (R:=R) u 6 (by decide) u6 (by omega))
  have p2 : BEval R (.set 6 (reg 6+13)) u1 1 u2 := by
    apply setV;exact ⟨by change u1.mem 6+13=top+13;rw [u16],(vr u1 6 (by decide) u16 (by omega : top<R)).2,(lit u1 (by omega : 13<R)).2⟩
  have p3:=setV 52 (lit u2 (by omega : 0<R))
  have p4:=setV 53 (lit u3 (by omega : 0<R))
  have p5:=setV 50 (vr (R:=R) h 54 (by decide) rfl rootFit)
  have at57 : d.mem 57=p := (df 57 (by decide)).trans ((fr 57 (by decide) (Or.inl (by omega))).trans
    ((keep 57 (by decide) (by decide) (by decide) (by decide)).trans ((uf 57 (Or.inl (by omega))).trans ((tf 57 (Or.inr (by decide))).trans src))))
  refine ⟨lk+(13+(1+(1+(1+(1+(jk+1)))))),13+jw,d,?_,by omega,.seq load (.seq leaf (.seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq join p5)))))),
    hi.trans (ui.trans ti),ho.trans (uo.trans to'),(df 6 (by decide)).trans (h6.trans total.symm),at57,?_,ownedOut,?_⟩
  · have l:=minLog N;unfold ticksPerRow at *;omega
  · rwa [total]
  · intro j nr range
    have no : j∉spliceRegisters := by intro h;simp [regs,h] at nr
    have low : j<7 ∨ 10<j := by simp [regs,spliceRegisters,splitRegisters,joinWorkRegs] at nr;omega
    have n6 : j≠6 := fun h=>nr (h ▸ (by decide : 6∈regs))
    have n50 : j≠50 := fun h=>nr (h ▸ (by decide : 50∈regs))
    have n51 : j≠51 := fun h=>nr (h ▸ (by decide : 51∈regs))
    have n52 : j≠52 := fun h=>nr (h ▸ (by decide : 52∈regs))
    have n53 : j≠53 := fun h=>nr (h ▸ (by decide : 53∈regs))
    exact (df _ n50).trans ((fr _ no (by omega)).trans ((keep j n6 n51 n52 n53).trans ((uf _ (by omega)).trans (tf _ low))))
private theorem loopRun {R B lo q bitBase N : ℕ} (w : ℕ→ℕ) (side : ℕ→Bool) (remaining built : List Row) (top : ℕ) (s : NatState)
    (rootLo : 128 ≤ lo) (start : lo ≤ top) (bf : B<R) (free : top+wordsPerRow N*remaining.length ≤ q)
    (beforeBits : top+wordsPerRow N*remaining.length ≤ bitBase) (high : q+6*remaining.length<R) (cap : bitBase<R) (Ncap : N+2<R)
    (total : remaining.length+built.length ≤ N) (ready : ∀r∈remaining,readyAt R B bitBase w side r)
    (bits : bitPlane bitBase side s.mem remaining) (rows : wordsAt s.mem q (buffer w remaining))
    (c6 : s.mem 6=top) (c46 : s.mem 46=bitBase) (c57 : s.mem 57=q+6*remaining.length) (c58 : s.mem 58=q)
    (root : optionPlaced B R top s 50 (build w side built)) (owns : fresh lo s 50 (build w side built)) :
    ∃ (cost words : ℕ) (d : NatState),cost ≤ ticksPerRow N*remaining.length+1 ∧ words ≤ wordsPerRow N*remaining.length ∧ BEval R loop s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 57=q ∧
      optionPlaced B R (top+words) d 50 (build w side (remaining++built)) ∧ fresh lo d 50 (build w side (remaining++built)) ∧
      ∀j,j∉regs → (j<top ∨ top+words ≤ j) → d.mem j=s.mem j := by
  induction remaining using List.reverseRecOn generalizing built top s with
  | nil=>
    simp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    exact ⟨1,0,s,le_rfl,le_rfl,.stop ⟨(vr s 58 (by decide) c58 (by omega : q<R)).2,(vr s 57 (by decide) c57 (by omega : q<R)).2⟩
      (by change s.mem 57 ≤ s.mem 58;omega),rfl,rfl,c6,c57,root,owns,fun _ _ _=>rfl⟩
  | append_singleton rs r ih=>
    have order : (rs++[r])++built=rs++(r::built) := by simp
    rw [order]
    simp only [List.length_append,List.length_singleton,Nat.mul_succ] at free beforeBits high total c57 ⊢
    let p:=q+6*rs.length
    let u:=s.put 57 p
    have uf {j : ℕ} (away : j≠57) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne away]
    have u57 : u.mem 57=p := by simp [u,NatState.put]
    have split : buffer w (rs++[r])=buffer w rs++rowWords w r := by simp [buffer]
    rw [split] at rows
    obtain ⟨earlier,last⟩:=arrCat.mp rows
    rw [bufLength] at last
    have row : wordsAt u.mem p (rowWords w r) := arrChange last (fun j hj _=>uf (by dsimp [p] at *;omega))
    have whereU:=optTransport _ s u 50 50 root le_rfl (uf (by decide)) (fun j low _=>uf (by omega))
    have ownedU : fresh lo u 50 (build w side built) := by
      intro j hj;rw [sameSet _ s u root (uf (by decide : 50≠57)) (fun j low _=>uf (by omega))] at hj;exact owns j hj
    have cnt : optCount (build w side built)=built.length := by
      rw [cachedCount _ (buildOK w side built).1,(buildOK w side built).2,List.length_map]
    have rBit := bits r (by simp)
    have upper : top+wordsPerRow N<R := by omega
    obtain ⟨k,z,v,kh,zh,run,vi,vo,v6,v57,tree,freshV,frame⟩:=added (N:=N) w side r (build w side built) u (by omega) start upper bf Ncap (by omega)
      (by dsimp [p];omega) (by dsimp [p];omega) (by omega) cap (ready _ (by simp)) ((uf (by decide)).trans c6) u57 ((uf (by decide)).trans c46)
      ((uf (by omega : bitBase+r.2≠57)).trans rBit) row (buildOK w side built).1 whereU ownedU
    have scan : BEval R (.set 57 (reg 57-6)) s 1 u := by
      change BEval _ _ _ _ (s.put 57 p);rw [show p=s.mem 57-6 by dsimp [p];omega]
      exact .set ⟨(vr s 57 (by decide) c57 (by omega)).2,(lit s (by omega : 6<R)).2⟩
    have outside (j : ℕ) (nr : j∉regs) (range : j<top ∨ top+z ≤ j) : v.mem j=s.mem j :=
      (frame _ nr range).trans (uf (fun eq=>nr (eq ▸ (by decide : 57∈regs))))
    have highKeep (j : ℕ) (h : top+z ≤ j) : v.mem j=s.mem j := outside _ (noReg _ (by omega)) (Or.inr h)
    have bitV : bitPlane bitBase side v.mem rs := by intro a ha;rw [highKeep _ (by omega)];exact bits a (by simp [ha])
    have rowsV:=arrChange earlier (fun j lo _=>highKeep j (by omega))
    have size : (r::built).length=1+built.length := by simp [Nat.add_comm]
    obtain ⟨tk,tw,d,th,wh,tail,di,do',d6,d57,result,origin,old⟩:=ih (r::built) (top+z) v (by omega) (by omega) (by omega) (by omega)
      (by rw [size];omega) (fun a ha=>ready a (by simp [ha])) bitV rowsV v6 ((outside 46 (by decide) (Or.inl (by omega))).trans c46)
      v57 ((outside 58 (by decide) (Or.inl (by omega))).trans c58) tree freshV
    have equation : top+(z+tw)=top+z+tw := by omega
    refine ⟨_,z+tw,d,by omega,by omega,.more ⟨(vr s 58 (by decide) c58 (by omega)).2,(vr s 57 (by decide) c57 (by omega)).2⟩
      (by change s.mem 58<s.mem 57;omega) (.seq scan run) tail,di.trans vi,do'.trans vo,d6.trans equation.symm,d57,?_,origin,?_⟩
    · rwa [equation]
    · intro j nr rng;exact (old _ nr (by omega)).trans (outside _ nr (by omega))
private theorem static : NativeReplacementTree.program.room := by
  have ss:=native_ordered_sequence_splice.1.2
  dsimp only [NativeReplacementTree.program,loop,addToken,loadToken,loadShape,loadNormal,loadPower,leafCmd,leafFields,emitFields,cell,pointer,Cmd.room,Expr.need]
  (repeat' first | exact ss | apply And.intro) <;> decide

private theorem physical : NativeReplacementTreeSpec := by
  refine ⟨?_,static,?_⟩
  · intro R B top q bitBase w side rs s
    dsimp only
    intro topLo bf free bitLo high cap Ncap ready bits rows c6 c46 c57 c58
    let u:=s.put 50 0
    have uf {j : ℕ} (away : j≠50) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne away]
    have init : optionPlaced B R top u 50 (build w side []) := by change u.mem 50=0;simp [u,NatState.put]
    have start : fresh top u 50 (build w side []) := by intro j h;exact False.elim ((Finset.notMem_empty j) h)
    have bitU : bitPlane bitBase side u.mem rs := by intro r hr;exact (uf (by omega : bitBase+r.2≠50)).trans (bits _ hr)
    have atU:=arrChange rows (fun j lo _=>uf (by omega))
    obtain ⟨cost,words,d,check,wc,run,di,do',endp,src,tree,origin,frame⟩:=loopRun w side rs [] top u topLo le_rfl bf free bitLo high cap Ncap
      (by simp) ready bitU atU ((uf (by decide)).trans c6) ((uf (by decide)).trans c46) ((uf (by decide)).trans c57) ((uf (by decide)).trans c58) init start
    rw [List.append_nil] at tree origin
    exact ⟨1+cost,words,d,by omega,wc,.seq (setV 50 (lit s (by omega : 0<R))) run,di,do',endp,src,tree,(buildOK w side rs).1,(buildOK w side rs).2,origin,
      fun j nr range=>(frame _ nr range).trans (uf (fun eq=>nr (eq ▸ (by decide : 50∈regs))))⟩
  · intro w t xs
    induction xs generalizing t with
    | nil=>rfl
    | cons x xs ih=>change rowWords w (x,(NumericParsePass.put t x).1)++buffer w (namedRows (NumericParsePass.put t x).2 xs)=_
                    rw [ih];rfl

private theorem spelled : ReplacementSpellingSpec := by
  intro op w side decode rs
  let view:=MeasuredParseEndpoints.ops op
  let label:=fun e : Entry=>decode e.2
  have mapped:=(measured_sequence_relabelling orderOps view label).2.2.2.2.1
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change MeasuredSequenceRelabelling.seq view label (splice orderOps (build w side rs) 0 0 (some (tip orderOps (entry w side r))))=_
    rw [mapped]
    change splice view (MeasuredSequenceRelabelling.seq view label (build w side rs)) 0 0 (some (tip view (decode r.2)))=_
    rw [show MeasuredSequenceRelabelling.seq view label (build w side rs)=LocalParseSplice.fromList op (rs.map fun r=>decode r.2) from ih]
    rfl

theorem solution : NativeReplacementTreeSpec ∧ ReplacementSpellingSpec := by
  exact ⟨physical,spelled⟩
