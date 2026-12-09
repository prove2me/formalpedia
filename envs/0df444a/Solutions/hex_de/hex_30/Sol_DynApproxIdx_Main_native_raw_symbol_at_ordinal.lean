-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_symbol_at_ordinal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:47:02.07598+00:00
-- url     : https://prove2.me/submissions/04607280-23b1-4d4d-a3c2-42e50bd267e1

import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeLetterIngress RangeTree.RAM SignatureArena NativeOrderedLookup OrderedNameTable MeasuredSequence
open RangeTree.RAM.Expr (reg)
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x :=
  ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem minus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e-f) (x-y) :=
  ⟨by change e.eval s.mem-f.eval s.mem=x-y;rw [a.1,b.1],a.2,b.2⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←ok.1];exact .set ok.2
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
private theorem site {B R top m p} (a : Bin) (ok : placed B R top m p a) : 128≤p ∧ p+13≤top := by cases a <;> exact ⟨ok.1,ok.2.1⟩
private theorem forkTag {B R top m p ar a b} (ok : placed B R top m p (.fork ar a b)) : m (p+0)=1 := ok.2.2.1 ⟨0,by decide⟩
private theorem forkCount {B R top m p ar a b} (ok : placed B R top m p (.fork ar a b)) : m (p+1)=a.raw.entries.length := ok.2.2.1 ⟨1,by decide⟩
private theorem tipTag {B R top m p k n} (ok : placed B R top m p (.tip k n)) : m (p+0)=0 := ok.2.2.1 ⟨0,by decide⟩
private theorem tipValue {B R top m p k n} (ok : placed B R top m p (.tip k n)) : m (p+1)=n := ok.2.2.1 ⟨1,by decide⟩
private theorem pathRun {R B top} (x : Bin) (s : NatState) (p i : ℕ) (cap : top<R) (size : x.raw.entries.length<R)
    (hi : i<x.raw.entries.length) (rp : s.mem 38=p) (ri : s.mem 39=i) (heap : placed B R top s.mem p x) :
    ∃ (cost id : ℕ) (d : NatState),cost ≤ 4*depth x+1 ∧ BEval R rankPath s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      (x.raw.entries.map Prod.snd)[i]?=some id ∧ id<R ∧ Value R d (cell 38 1) id ∧ ∀j,j≠38 → j≠39 → d.mem j=s.mem j := by
  induction x generalizing s p i with
  | tip k n =>
    have ⟨lo,lim⟩:=site _ heap
    have zero := vc (R:=R) s 38 0 p 0 (by decide) rp lo (by omega) (tipTag heap) (by omega)
    have fit : n<R := by have v:=heap.2.2.2.2;omega
    have h : i=0 := by change i<1 at hi;omega
    have stop : BEval R rankPath s 1 s := Executes.stop (a:=(0 : Expr)) (b:=cell 38 0) ⟨(lit s (by omega : 0<R)).2,zero.2⟩ (by rw [zero.1];exact le_rfl)
    exact ⟨1,n,s,by simp [depth],stop,rfl,rfl,by rw [h];rfl,fit,vc (R:=R) s 38 1 p n (by decide) rp lo (by omega) (tipValue heap) fit,fun _ _ _=>rfl⟩
  | fork ar a b ia ib =>
    have ⟨lo,lim⟩:=site _ heap
    have tag := vc (R:=R) s 38 0 p 1 (by decide) rp lo (by omega) (forkTag heap) (by omega)
    have test : (0 : Expr).small R s.mem ∧ (cell 38 0).small R s.mem := ⟨(lit s (by omega : 0<R)).2,tag.2⟩
    have hit : (0 : Expr).eval s.mem<(cell 38 0).eval s.mem := by rw [tag.1];exact Nat.zero_lt_one
    have len : (Bin.fork ar a b).raw.entries.length=a.raw.entries.length+b.raw.entries.length := List.length_append
    rw [len] at size hi
    have cnt := vc (R:=R) s 38 1 p a.raw.entries.length (by decide) rp lo (by omega) (forkCount heap) (by omega)
    have ind := vr s 39 (by decide) ri (by omega : i<R)
    let l:=s.mem (p+5)
    let r:=s.mem (p+6)
    have ha : placed B R top s.mem l a:=heap.2.2.2.1
    have hb : placed B R top s.mem r b:=heap.2.2.2.2
    by_cases h : i<a.raw.entries.length
    · have lf: l<R:=by have z:=(site _ ha).2;omega
      let u:=s.put 38 l
      have fr (j : ℕ) (hj : j≠38) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne hj]
      have move:=setV 38 (vc (R:=R) s 38 5 p l (by decide) rp lo (by omega) rfl lf)
      have branch : BEval R rankBranch s (1+1) u := .yes ⟨ind.2,cnt.2⟩ (by rw [ind.1,cnt.1];exact h) move
      obtain ⟨n,id,d,nt,act,di,do',named,fit,loc,df⟩:=ia u l i (by omega) h (by simp [u,NatState.put]) ((fr 39 (by decide)).trans ri)
        (regFrame _ ha (fun j hj _=>fr j (by omega)))
      refine ⟨_,id,d,by simp only [depth];have k:=Nat.le_max_left (depth a) (depth b);omega,.more test hit branch act,di,do',?_,fit,loc,?_⟩
      · change ((a.raw.entries++b.raw.entries).map Prod.snd)[i]?=some id
        rw [List.map_append,List.getElem?_append_left (by simpa using h)];exact named
      · intro j h38 h39;exact (df j h38 h39).trans (fr _ h38)
    · have rf : r<R:=by have z:=(site _ hb).2;omega
      let v:=s.put 39 (i-a.raw.entries.length)
      let u:=v.put 38 r
      have vf (j : ℕ) (hj : j≠39) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne hj]
      have fr (j : ℕ) (h38 : j≠38) (h39 : j≠39) : u.mem j=s.mem j := by simp [u,v,NatState.put,Function.update_of_ne h38,Function.update_of_ne h39]
      have move:=setV 38 (vc (R:=R) v 38 6 p r (by decide) ((vf 38 (by decide)).trans rp) lo (by omega) (vf _ (by omega)) rf)
      have sub:=setV 39 (minus ind cnt)
      have branch : BEval R rankBranch s (1+(1+1)) u := .no ⟨ind.2,cnt.2⟩ (by rw [ind.1,cnt.1];omega) (.seq sub move)
      obtain ⟨n,id,d,nt,act,di,do',named,fit,loc,df⟩:=ib u r (i-a.raw.entries.length) (by omega) (by omega)
        (by simp [u,NatState.put]) (by simp [u,v,NatState.put]) (regFrame _ hb (fun j hj _=>fr j (by omega) (by omega)))
      refine ⟨_,id,d,by simp only [depth];have k:=Nat.le_max_right (depth a) (depth b);omega,.more test hit branch act,di,do',?_,fit,loc,?_⟩
      · change ((a.raw.entries++b.raw.entries).map Prod.snd)[i]?=some id
        rw [List.map_append,List.getElem?_append_right (by simp;omega),List.length_map];exact named
      · intro j h38 h39;exact (df j h38 h39).trans (fr _ h38 h39)

private theorem ordinalCorrect : NativeOrdinalLeafSpec := by
  refine ⟨?_,?_⟩
  · intro R B top p i x s cap size hi rp ri heap
    obtain ⟨n,id,d,nt,act,di,do',named,fit,loc,df⟩:=pathRun x s p i cap size hi rp ri heap
    let u:=d.put 56 id
    have uid : u.mem 56=id := by simp [u,NatState.put]
    refine ⟨_,u,by omega,.seq act (setV 56 loc),di,do',by rwa [uid],uid ▸ fit,?_⟩
    intro j h38 h39 h56
    simpa [u,NatState.put,Function.update_of_ne h56] using df j h38 h39
  · dsimp [ordinal,rankPath,rankBranch,cell,pointer,Cmd.room,Expr.need];decide
private theorem atSpells {L : List ParseSymbol} {ids : List ℕ} {xs : List ParseSymbol} (hs : spells L ids xs) (i id : ℕ) (x : ParseSymbol)
    (hi : ids[i]?=some id) (hx : xs[i]?=some x) : L[id]?=some x := by
  induction hs generalizing i with
  | nil=>simp at hi
  | cons h _ ih=>cases i with
    | zero=>cases hi;cases hx;exact h
    | succ i=>exact ih i hi hx
private theorem rawCorrect : NativeRawOrdinalSpec := by
  refine ⟨?_,?_⟩
  · intro R B top p i rb a x s L T cap names size pick fit rp ri rbv rblo rbhi inv heap
    have eqL : x.raw.entries.length=T.length:=by simpa using names.length_eq
    have hi := (List.getElem?_eq_some_iff.mp pick).choose
    obtain ⟨n,d,nt,act,di,do',id,idfit,df⟩:=ordinalCorrect.1 R B top p i x s cap (by omega) (by omega) rp ri heap
    have refers : L[d.mem 56]?=some (.letter a) := atSpells names i (d.mem 56) (.letter a) id (by simp [List.getElem?_map,pick])
    have lim := (List.getElem?_eq_some_iff.mp refers).choose
    have dp := (df 48 (by decide) (by decide) (by decide)).trans rbv
    have addr : (reg 48+reg 56).eval d.mem=rb+d.mem 56 := by simp [Expr.eval,Op.nat,dp]
    have v : Value R d (.load (reg 48+reg 56)) a := by
      have word := (df (rb+d.mem 56) (by omega) (by omega) (by omega)).trans (inv _ _ refers)
      refine ⟨by change d.mem ((reg 48+reg 56).eval d.mem)=a;rwa [addr],⟨(vr d 48 (by decide) dp (by omega : rb<R)).2,(vr d 56 (by decide) rfl idfit).2⟩,Or.inr (by rw [addr];omega),?_⟩
      rw [addr,word];exact fit
    let u:=d.put 46 a
    have u56 : u.mem 56=d.mem 56:=by simp [u,NatState.put]
    refine ⟨_,u,by omega,.seq act (setV 46 v),di,do',by rwa [u56],by rwa [u56],by simp [u,NatState.put],?_⟩
    intro j h38 h39 h46 h56;simpa [u,NatState.put,Function.update_of_ne h46] using df _ h38 h39 h56
  · exact ⟨ordinalCorrect.2,by dsimp [rawRead,Cmd.room,Expr.need];decide⟩

theorem solution : NativeOrdinalLeafSpec ∧ NativeRawOrdinalSpec := by
  exact ⟨ordinalCorrect,rawCorrect⟩
