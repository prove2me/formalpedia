-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_singleton_install
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T11:01:40.259703+00:00
-- url     : https://prove2.me/submissions/fbd0d52b-c834-4cb3-ba27-11afafa18a58

import Definitions.hex_0d.hex_da.Def_DynApproxIdx_Main_NativeStringSeed

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers
open NativeLiteralSliceEqual
open NativeFragmentEndpoint (depth)
open NativeContextRead (treeAt base)
open SignatureArena (Bin)
open StaticErrataOracleIndex (Corpus wordAt)
def Region (F q : ℕ) (m m' : ℕ → ℕ) := ∀ i, F ≤ i → i < q → m' i = m i

variable {F R H q tag d : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {m m' : ℕ → ℕ} {ops : List FragmentPass} {xs : List ParseSymbol}

theorem placed_frame {C p : ℕ} {f : Bin → NativeParseInfo.Summary} {a : Bin}
    (frame : Region F q m m') (place : Placed F C m p a) (old : treeAt R C q f m p a) :
    treeAt R C q f m' p a ∧ Placed F C m' p a := by
  induction a generalizing p with
  | tip =>
    rw [treeAt] at old ⊢
    rw [Placed] at place ⊢
    obtain ⟨lo,hi,blo,bhi,st,rest⟩ := old
    obtain ⟨pl,bl,_⟩ := place
    refine ⟨⟨lo,hi,blo,bhi,?_,rest⟩,⟨pl,bl,trivial⟩⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame _ (by omega) (by omega)]
    exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at old ⊢
    rw [Placed] at place ⊢
    obtain ⟨lo,hi,blo,bhi,st,ct,sz,al,ar⟩ := old
    obtain ⟨pl,bl,pa,pb⟩ := place
    obtain ⟨la,lp⟩ := l pa al
    obtain ⟨ra,rp⟩ := r pb ar
    rw [frame (p+5) (by omega) (by omega),frame (p+6) (by omega) (by omega)]
    refine ⟨⟨lo,hi,blo,bhi,?_,ct,sz,la,ra⟩,pl,bl,lp,rp⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame _ (by omega) (by omega)]
    exact st i bound

theorem sourced_frame {op a} (fr : Region F q m m') (lo : F ≤ d) (pl : Rooted F m a)
    (row : RowSource R q d name inv op xs a m) :
    RowSource R q d name inv op xs a m' ∧ Rooted F m' a := by
  have both : NativeFragmentEndpoint.Frontier R a.row.companion q op a.decode name m' a.row.source a.tree ∧ Rooted F m' a := by
    have tr := row.tree
    cases e : a.tree with
    | none => exact ⟨trivial,by intro u hu;rw [e] at hu;cases hu⟩
    | some u =>
      rw [e] at tr
      obtain ⟨g,k⟩ := placed_frame fr (pl _ e) tr.1
      refine ⟨⟨g,tr.2⟩,?_⟩
      intro v hv
      rw [e] at hv
      cases hv
      exact k
  refine ⟨⟨row.low,row.endRow,?_,row.rootFit,row.planeFit,row.population,row.mode,
    row.content,both.1,row.names⟩,both.2⟩
  intro i
  have hi := row.endRow
  simp only [FixedScaleController.rowAddress,Nat.mul_zero,Nat.add_zero]
  rw [fr _ (by omega) (by omega)]
  exact row.entry i

theorem Shelf.frame (h : Shelf F R H q tag name inv m d xs ops) (fr : Region F q m m') :
    Shelf F R H q tag name inv m' d xs ops := by
  induction h with
  | last lo term =>
    exact .last lo ⟨term.low,term.high,term.single,(fr tag lo term.high).trans term.stored,term.names⟩
  | step lo pl row low _ ih =>
    obtain ⟨row',pl'⟩ := sourced_frame fr lo pl row
    exact .step lo pl' row' low ih

end DynApproxIdx.Main.StringDrivers
namespace DynApproxIdx.Main.StringDrivers
open StaticErrataOracleIndex (Corpus wordAt)
open SignatureArena (Bin)
variable {F R H q B p n i : ℕ} {m m' : ℕ → ℕ} {e : Descriptor} {a : List ℕ}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {ops : List FragmentPass}
  {C : Corpus}

theorem Payload.frame (h : Payload F R H q B ops name inv m e a) (fr : Region F q m m') :
    Payload F R H q B ops name inv m' e a := by
  refine ⟨h.size,h.start,h.stop,?_,h.root,h.top,h.column.frame fr⟩
  intro j hj
  have l := h.start
  have u := h.stop
  rw [fr _ (by omega) (by omega)]
  exact h.data j hj

def Changed (d : ℕ) (m m' : ℕ → ℕ) := ∀ i, (i < d ∨ d+4 ≤ i) → m' i = m i

theorem Pool.replace (h : Pool F R H q B p ops name inv m C) (hi : i < C.size)
    (new : Payload F R H q B ops name inv m e a)
    (write : installed m' (slot p i) a.length e) (fr : Changed (slot p i) m m') :
    Pool F R H q B p ops name inv m' (C.set i a hi) := by
  have gap := h.gap
  unfold slot at gap
  have same : Region F q m m' := fun j lo _ => fr j (.inr (by unfold slot;omega))
  refine ⟨h.low,by simpa using h.gap,h.high,h.fits,h.depth,h.bound,by simpa using h.size,?_,?_,?_,?_,?_⟩
  · rw [fr _ (.inl (by unfold slot;omega)),h.n,Array.size_set]
  · rw [fr _ (.inl (by unfold slot;omega)),h.passes]
  · rw [fr _ (.inl (by unfold slot;omega)),h.temp]
  · rw [fr _ (.inl (by unfold slot;omega)),h.limit]
  intro j hj
  rw [Array.size_set] at hj
  by_cases he : i=j
  · subst j
    have eq : wordAt (C.set i a hi) i = a := by simp [wordAt]
    rw [eq]
    exact ⟨e,write,new.frame same⟩
  · have eq : wordAt (C.set i a hi) j = wordAt C j := by simp [wordAt,he]
    rw [eq]
    obtain ⟨v,old,g⟩ := h.entry j hj
    refine ⟨v,?_,g.frame same⟩
    unfold installed
    rw [fr (slot p j) (by unfold slot;omega),fr (slot p j+1) (by unfold slot;omega),
        fr (slot p j+2) (by unfold slot;omega),fr (slot p j+3) (by unfold slot;omega)]
    exact old

end DynApproxIdx.Main.StringDrivers
namespace DynApproxIdx.Main.StringDrivers
open SignatureArena (Bin)
variable {F G R H q d j n tag B : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {m m' f : ℕ → ℕ} {ops : List FragmentPass} {xs : List ParseSymbol}

theorem Placed.weaken {C p : ℕ} {t : Bin} (h : Placed G C m p t) (le : F ≤ G) : Placed F C m p t := by
  induction t generalizing p with
  | tip =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,trivial⟩
  | fork _ a b ia ib =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,ia h.2.2.1,ib h.2.2.2⟩

theorem Shelf.lower {tag xs} (s : Shelf G R H q tag name inv m d xs ops) (le : F ≤ G) :
    Shelf F R H q tag name inv m d xs ops := by
  induction s with
  | last l t => exact .last (le.trans l) t
  | step lo pl row small _ ih =>
    exact .step (le.trans lo) (fun u hu => (pl u hu).weaken le) row small ih

theorem Payload.lower {e a} (h : Payload G R H q B ops name inv m e a) (le : F ≤ G) :
    Payload F R H q B ops name inv m e a :=
  ⟨h.size,le.trans h.start,h.stop,h.data,h.root,h.top,h.column.lower le⟩

end DynApproxIdx.Main.StringDrivers

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def Valued (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) :=
  ∀ t : NatState, (∀ j < 64, t.mem j=s.mem j) → e.small R t.mem ∧ e.eval t.mem=x

def Cells (m : ℕ → ℕ) (d : ℕ) (xs : List ℕ) := ∀ i < xs.length, m (d+i) = xs[i]!

structure Burst (s t : NatState) (d : ℕ) (xs : List ℕ) : Prop where
  cells : Cells t.mem d xs
  keep : ∀ j, (j < d ∨ d+xs.length ≤ j) → t.mem j=s.mem j
  inp : t.input=s.input
  out : t.output=s.output

variable {R d i j v x y : ℕ} {p e f : Expr} {s t : NatState} {xs : List ℕ} {es : List Expr}

theorem literal (ok : x < R) : Valued R s (.lit x) x := fun _ _ => ⟨ok,rfl⟩

theorem register (low : i < 64) (value : s.mem i=x) (ok : x < R) : Valued R s (reg i) x := by
  intro u keep
  have h := (keep i low).trans value
  exact ⟨⟨.inl low,h.symm ▸ ok⟩,h⟩

theorem Valued.add (u : Valued R s e x) (w : Valued R s f y) : Valued R s (e+f) (x+y) := by
  intro t fr
  exact ⟨⟨(u t fr).1,(w t fr).1⟩,congrArg₂ Nat.add (u t fr).2 (w t fr).2⟩

theorem Valued.mul (u : Valued R s e x) (w : Valued R s f y) : Valued R s (e*f) (x*y) := by
  intro t fr
  exact ⟨⟨(u t fr).1,(w t fr).1⟩,congrArg₂ Nat.mul (u t fr).2 (w t fr).2⟩

theorem Valued.keep (u : Valued R s e x) (same : ∀ i < 64,t.mem i=s.mem i) :
    Valued R t e x :=
  fun _ fr => u _ (fun j l => (fr j l).trans (same j l))

theorem blast_run (ptr : Valued R s p d) (vs : List.Forall₂ (Valued R s) es xs)
    (same : ∀ j < 64, t.mem j=s.mem j)
    (low : 128 ≤ d+i) (high : d+i+xs.length ≤ R) :
    ∃ u, BEval R (blast p i es) t xs.length u ∧ Burst t u (d+i) xs := by
  induction vs generalizing i t with
  | nil => exact ⟨t,.skip _,by simp [Cells],fun _ _ => rfl,rfl,rfl⟩
  | @cons e x es xs ev _ ih =>
    rw [List.length_cons] at high ⊢
    let w := t.put (d+i) x
    have pa := (ptr.add (literal (by omega : i<R))) t same
    have va := ev t same
    have first : BEval R (.store (p+.lit i) e) t 1 w := by
      have a := pa.2
      have b := va.2
      unfold w
      conv_rhs => rw [←a,←b]
      exact .store pa.1 (.inr (by rw [a];omega)) va.1
    have keep (j : ℕ) (ne : j ≠ d+i) : w.mem j=t.mem j := Function.update_of_ne ne _ _
    obtain ⟨u,ev',g⟩ := ih (i:=i+1) (t:=w) (fun j hj => (keep j (by omega)).trans (same j hj))
      (by omega) (by omega)
    rw [Nat.add_comm xs.length 1]
    refine ⟨u,.seq first ev',?_,?_,g.inp,g.out⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [g.keep _ (.inl (by omega))]
        simp [w,NatState.put]
      | succ j =>
        rw [show d+i+j.succ=d+(i+1)+j by omega]
        rw [List.length_cons] at hj
        simpa using g.cells j (by omega)
    · intro j sep
      rw [List.length_cons] at sep
      exact (g.keep _ (by omega)).trans (keep _ (by omega))

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open NativeLiteralSliceEqual
open NativeContextRead (base word numeric size treeAt)
open NativeParseInfo (leaf flag)
open NativeFragmentEndpoint (Frontier depth)
open SignatureArena (Bin)
open FixedScaleController (PassRow rowAddress)

def tip (id : ℕ) : Bin := .tip (.letter id) id

def row (p C : ℕ) (op : FragmentPass) : PassRow := ⟨p,1,half op,0,C⟩

def side (p C id : ℕ) (op : FragmentPass) (inv : ℕ → ParseSymbol) : Side :=
  ⟨row p C op,some (tip id),inv⟩

theorem singleton_numeric (op : FragmentPass) (name : ParseSymbol → ℕ) (x : ParseSymbol)
    (raw : x.spell.length=1) : numeric op name [x] = leaf (name x) 1 (flag op x) := by
  cases op <;> simp [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,
    MeasuredParseEndpoints.runPrefix,fragmentSpelling,FragmentPass.apply,runLevel,parseRuns,
    halfLevel,raw,leaf]

variable {p D C q R : ℕ} {m : ℕ → ℕ} {x : ParseSymbol} {op : FragmentPass}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}

theorem tip_row (low : 128 ≤ p) (start : p ≤ D) (stop : D+5 ≤ q) (hi : base C p+19 ≤ q)
    (lim : q ≤ R) (raw : x.spell.length=1) (small : name x+1<R) (decode : inv (name x)=x)
    (entry : Cells m D (row p C op).words)
    (summary : Cells m (base C p+10) (leaf (name x) 1 (flag op x)).words) :
    Rooted p m (side p C (name x) op inv) ∧
    RowSource R q D name inv op [x] (side p C (name x) op inv) m ∧
    depth (side p C (name x) op inv).tree = 0 := by
  unfold base at hi
  have spell : word inv (tip (name x))=[x] := by simp [tip,word,decode]
  refine ⟨?_,⟨by omega,stop,?_,by change p<R;omega,by change C<R;omega,rfl,rfl,
    spell,?_,?_⟩,rfl⟩
  · intro u hu
    change some (tip (name x))=some u at hu
    cases hu
    change Placed p C m p (.tip (.letter (name x)) (name x))
    rw [Placed]
    exact ⟨le_refl _,by change p≤C+32*p;omega,trivial⟩
  · intro i
    simpa only [side,rowAddress,Nat.mul_zero,Nat.add_zero] using entry i.val (by exact i.isLt)
  · change Frontier R C q op inv name m p (some (tip (name x)))
    rw [Frontier]
    unfold tip at spell ⊢
    rw [treeAt]
    simp only [spell,singleton_numeric op name x raw]
    refine ⟨⟨low,by omega,by unfold base;omega,hi,summary,rfl,by change 1<R;omega,trivial⟩,
      by simp only [List.length_singleton];omega,?_,?_,?_⟩
    · simp [fragmentSpelling,raw];omega
    · simpa using small
    · simp
  · simpa [Names] using And.intro small decode

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open NativeContextRead (base)
open NativeParseInfo (leaf)

def headers (p C : ℕ) : List ℕ := [p,1,0,0,C,p,1,1,0,C+9]
def summaries (id next bit : ℕ) := (leaf id 1 0).words ++ (leaf next 1 bit).words
variable {p D C n id N M stride x R q : ℕ} {s t : NatState}

theorem Args.keep (a : Args p D C n id N M stride x s) (keep : ∀ j < 9, t.mem j=s.mem j) :
    Args p D C n id N M stride x t := by
  constructor
  all_goals rw [keep _ (by decide)]
  all_goals first | exact a.source | exact a.rows | exact a.comp | exact a.rounds | exact a.token |
    exact a.powers | exact a.masks | exact a.jump | exact a.raw

theorem Space.step (a : Space R q p D C (n+1) N M stride x) :
    Space R q p (D+10) (C+18) n N (M+stride) stride x := by
  obtain ⟨lo,start,rows,cache,fit,nt,nf,ms,mf,raw,sp⟩ := a
  unfold pos base at rows cache
  rw [Nat.add_mul,one_mul] at mf
  constructor <;> first | omega | (simp only [pos,base];omega)

theorem seed_room : seed.room := by
  simp [seed,body,fetch,writeRows,rowValues,cacheValues,tipValues,cachePtr,blast,
    advance,closeRows,Cmd.room,Expr.need]
  decide

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

variable {p D C n id N M stride x R q next bit : ℕ} {s t : NatState}

theorem getWord {i j k a b v : ℕ}
    (ii : i < 64) (jj : j < 64)
    (ia : s.mem i=a) (jb : s.mem j=b) (lo : 128 ≤ a+b) (hi : a+b<R)
    (value : s.mem (a+b)=v) (bound : v<R) :
    BEval R (.set k (.load (reg i+reg j))) s 1 (s.put k v) := by
  have e : (reg i+reg j).eval s.mem = a+b := congrArg₂ Nat.add ia jb
  have read : (Expr.load (reg i+reg j)).eval s.mem=v := (congrArg s.mem e).trans value
  conv_rhs => rw [←read]
  exact .set ⟨⟨⟨.inl ii,by rw [ia];omega⟩,⟨.inl jj,by rw [jb];omega⟩⟩,
    .inr (by rw [e];omega),by rw [e,value];exact bound⟩

theorem fetch_run (a : Args p D C (n+1) id N M stride x s) (h : Space R q p D C (n+1) N M stride x)
    (current : id < stride) (small : next < stride) (side : bit ≤ 1)
    (dict : s.mem (N+id)=next) (mask : s.mem (M+next)=bit) :
    ∃ t, BEval R fetch s 2 t ∧ Args p D C (n+1) id N M stride x t ∧
      t.mem 9=next ∧ t.mem 10=bit ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ j,11 ≤ j → t.mem j=s.mem j := by
  obtain ⟨lo,start,rows,cache,fit,nt,nf,ms,mf,raw,sp⟩ := h
  rw [Nat.add_mul,one_mul] at mf
  let u := s.put 9 next
  have one := getWord (k:=9) (R:=R) (by decide) (by decide) a.powers a.token
    (by omega) (by omega) dict (by omega)
  have two := getWord (k:=10) (R:=R) (i:=6) (j:=9) (s:=u) (a:=M) (b:=next) (v:=bit)
    (by decide) (by decide) (by simp [u,NatState.put,a.masks]) (by simp [u,NatState.put])
    (by omega) (by omega) ((Function.update_of_ne (by omega : M+next≠9) _ _).trans mask) (by omega)
  have keep (j : ℕ) (h1 : j ≠ 10) (h2 : j ≠ 9) : (u.put 10 bit).mem j=s.mem j :=
    (Function.update_of_ne h1 _ _).trans (Function.update_of_ne h2 _ _)
  exact ⟨u.put 10 bit,.seq one two,a.keep (fun j hj => keep j (by omega) (by omega)),
    by simp [u,NatState.put],by simp [NatState.put],rfl,rfl,fun j hj => keep j (by omega) (by omega)⟩

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

variable {p D C n id N M stride x R q next bit : ℕ} {s t : NatState}

theorem putVal {e : Expr} {r v : ℕ} (ok : Valued R s e v) :
    BEval R (.set r e) s 1 (s.put r v) := by
  obtain ⟨a,b⟩ := ok s (fun _ _ => rfl)
  conv_rhs => rw [←b]
  exact .set a

theorem advance_run (a : Args p D C (n+1) id N M stride x s)
    (h : Space R q p D C (n+1) N M stride x)
    (small : next < stride) (token : s.mem 9=next) :
    ∃ t, BEval R advance s 5 t ∧ Args p (D+10) (C+18) n next N (M+stride) stride x t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀ j,11 ≤ j → t.mem j=s.mem j := by
  obtain ⟨lo,start,rows,cache,fit,nt,nf,ms,mf,raw,sp⟩ := h
  rw [Nat.add_mul,one_mul] at mf
  unfold pos NativeContextRead.base at rows cache
  let u := s.put 1 (D+10)
  let v := u.put 2 (C+18)
  let w := v.put 3 n
  let z := w.put 4 next
  let y := z.put 6 (M+stride)
  have one : BEval R (.set 1 (reg 1+10)) s 1 u :=
    putVal ((register (by decide) a.rows (by omega : D<R)).add (literal (by omega : 10 < R)))
  have two : BEval R (.set 2 (reg 2+18)) u 1 v :=
    putVal ((register (by decide) (by simp [u,NatState.put,a.comp] : u.mem 2=C) (by omega : C<R)).add
      (literal (by omega : 18 < R)))
  have dec : Valued R v (reg 3-1) n := by
    intro b same
    have eq := (same 3 (by decide)).trans (show v.mem 3=n+1 by simp [v,u,NatState.put,a.rounds])
    exact ⟨⟨⟨.inl (by decide),by omega⟩,(by omega : 1<R)⟩,show b.mem 3-1=n by omega⟩
  have three : BEval R (.set 3 (reg 3-1)) v 1 w := putVal dec
  have four : BEval R (.set 4 (reg 9)) w 1 z :=
    putVal (register (by decide) (by simp [w,v,u,NatState.put,token] : w.mem 9=next) (by omega))
  have five : BEval R (.set 6 (reg 6+reg 7)) z 1 y :=
    putVal ((register (by decide) (by simp [z,w,v,u,NatState.put,a.masks] : z.mem 6=M) (by omega : M<R)).add
      (register (by decide) (by simp [z,w,v,u,NatState.put,a.jump] : z.mem 7=stride) (by omega)))
  refine ⟨y,.seq one (.seq two (.seq three (.seq four five))),?_,rfl,rfl,?_⟩
  · constructor <;> simp [y,z,w,v,u,NatState.put,a.source,a.powers,a.jump,a.raw]
  · intro j hj
    simp only [y,z,w,v,u,NatState.put]
    rw [Function.update_of_ne (by omega : j ≠ 6),Function.update_of_ne (by omega : j ≠ 4),
      Function.update_of_ne (by omega : j ≠ 3),Function.update_of_ne (by omega : j ≠ 2),
      Function.update_of_ne (by omega : j ≠ 1)]

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

variable {p D C n id N M stride x R q next bit : ℕ} {s t : NatState}

structure Written (s t : NatState) (D C p id next bit : ℕ) : Prop where
  rows : Cells t.mem D (headers p C)
  cache : Cells t.mem (pos C p) (summaries id next bit)
  inp : t.input=s.input
  out : t.output=s.output
  same : ∀ j, (j<D ∨ D+10 ≤ j) → (j<pos C p ∨ pos C p+18 ≤ j) → t.mem j=s.mem j

theorem write_run (a : Args p D C (n+1) id N M stride x s)
    (h : Space R q p D C (n+1) N M stride x)
    (current : id < stride) (small : next < stride) (side : bit ≤ 1)
    (key : s.mem 9=next) (flag : s.mem 10=bit) :
    ∃ t, BEval R writeRows s 28 t ∧ Args p D C (n+1) id N M stride x t ∧
      Written s t D C p id next bit := by
  obtain ⟨lo,start,rows,cache,fit,nt,nf,ms,mf,raw,sp⟩ := h
  have big : C < R ∧ 128 ≤ pos C p := by unfold pos NativeContextRead.base at cache ⊢;omega
  have o := literal (s:=s) (by omega : 1<R)
  have z := literal (s:=s) (by omega : 0<R)
  have root := register (by decide) a.source (by omega : p<R)
  have plane := register (by decide) a.comp (by omega : C<R)
  have plane' := plane.add (literal (by omega : 9<R))
  have first := (register (by decide) a.token (by omega : id<R)).add o
  have second := (register (by decide) key (by omega : next<R)).add o
  have b := register (by decide) flag (by omega : bit<R)
  have er : List.Forall₂ (Valued R s) rowValues (headers p C) := (.cons root (.cons o (.cons z (.cons z (.cons plane (.cons root (.cons o (.cons o (.cons z (.cons plane' .nil))))))))))
  have ec : List.Forall₂ (Valued R s) cacheValues (summaries id next bit) := (.cons o (.cons o (.cons o (.cons first (.cons first (.cons o (.cons o (.cons z (.cons z (.cons o (.cons o (.cons o (.cons second (.cons second (.cons o (.cons o (.cons b (.cons b .nil))))))))))))))))))
  have addr : Valued R s cachePtr (pos C p) :=
    (plane.add ((literal (by omega : 32<R)).mul root)).add (literal (by omega : 10<R))
  have low := register (by decide) a.rows (by omega : D<R)
  obtain ⟨u,e1,g1⟩ := blast_run (i:=0) (t:=s) low er (fun _ _ => rfl) (by omega)
    (by change D+0+10≤R;omega)
  have fr1 (j : ℕ) (hj : j < 64) : u.mem j=s.mem j := g1.keep _ (.inl (by omega))
  obtain ⟨v,e2,g2⟩ := blast_run (i:=0) addr ec fr1 (by omega) (by change pos C p+0+18≤R;omega)
  have keep (j : ℕ) (h1 : j<D ∨ D+10 ≤ j) (h2 : j<pos C p ∨ pos C p+18 ≤ j) :
      v.mem j=s.mem j := (g2.keep j h2).trans (g1.keep j h1)
  refine ⟨v,.seq e1 e2,a.keep (fun j hj => keep j (by omega) (by omega)),?_,
    g2.cells,g2.inp.trans g1.inp,g2.out.trans g1.out,keep⟩
  intro i hi
  change i < 10 at hi
  exact (g2.keep _ (.inl (by omega))).trans (g1.cells i hi)

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open NativeParseInfo (flag)
open NativeContextRead (base)

variable {stride N M q p C D R : ℕ} {m m' : ℕ → ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {a : ParseSymbol} {masks : List (Finset ParseSymbol)} {S : Finset ParseSymbol}

theorem Meta.current (h : Meta stride N name inv m M a masks) :
    name a < stride ∧ inv (name a)=a := by
  cases h <;> exact ⟨by assumption,by assumption⟩

theorem Meta.frame (h : Meta stride N name inv m M a masks) (low : q ≤ N) (high : q ≤ M)
    (fr : ∀ j, q ≤ j → m' j=m j) : Meta stride N name inv m' M a masks := by
  induction h with
  | last sm de => exact .last sm de
  | step sm de dict mask _ ih =>
    exact .step sm de ((fr _ (by omega)).trans dict) ((fr _ (by omega)).trans mask) (ih (by omega))

theorem raw_power (raw : a.spell.length=1) : (ParseSymbol.power a 1).spell.length=1 := by
  simp [ParseSymbol.spell,raw]

theorem bit_small (op : FragmentPass) (a : ParseSymbol) : flag op a ≤ 1 := by
  cases op <;> simp [flag]
  split <;> decide

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

variable {p D C n id N M stride x R q next bit : ℕ} {s t : NatState}

theorem body_run (a : Args p D C (n+1) id N M stride x s) (h : Space R q p D C (n+1) N M stride x)
    (current : id < stride) (small : next < stride) (side : bit ≤ 1)
    (dict : s.mem (N+id)=next) (mask : s.mem (M+next)=bit) :
    ∃ t, BEval R body s 35 t ∧ Args p (D+10) (C+18) n next N (M+stride) stride x t ∧
      Cells t.mem D (headers p C) ∧ Cells t.mem (pos C p) (summaries id next bit) ∧
      t.input=s.input ∧ t.output=s.output ∧
      ∀ j, 11 ≤ j → (j<D ∨ D+10 ≤ j) → (j<pos C p ∨ pos C p+18 ≤ j) → t.mem j=s.mem j := by
  obtain ⟨u,eu,au,k,b,iu,ou,fu⟩ := fetch_run a h current small side dict mask
  obtain ⟨v,ev,av,g⟩ := write_run au h current small side k b
  have l := h.low
  have r := h.floor
  have c : 128 ≤ pos C p := by unfold pos NativeContextRead.base;omega
  have token := (g.same 9 (.inl (by omega)) (.inl (by omega))).trans k
  obtain ⟨t,et,at',it,ot,ft⟩ := advance_run av h small token
  refine ⟨t,.seq eu (.seq ev et),at',?_,?_,it.trans (g.inp.trans iu),ot.trans (g.out.trans ou),?_⟩
  · intro i hi
    exact (ft _ (by omega)).trans (g.rows i hi)
  · intro i hi
    exact (ft _ (by omega)).trans (g.cache i hi)
  · intro j hj h1 h2
    exact (ft j hj).trans ((g.same j h1 h2).trans (fu j hj))

theorem close_run (a : Args p D C 0 id N M stride x s) (h : Space R q p D C 0 N M stride x)
    (current : id < stride) :
    ∃ t, BEval R closeRows s 3 t ∧ Burst s t D [id+1,x,0] := by
  obtain ⟨lo,start,rows,cache,fit,nt,nf,ms,mf,raw,sp⟩ := h
  have vals : List.Forall₂ (Valued R s) [reg 4+1,reg 8,0] [id+1,x,0] :=
    .cons ((register (by decide) a.token (by omega : id<R)).add (literal (by omega : 1<R)))
      (.cons (register (by decide) a.raw raw) (.cons (literal (by omega : 0<R)) .nil))
  exact blast_run (i:=0) (register (by decide) a.rows (by omega : D<R)) vals
    (fun _ _ => rfl) (by omega) (by change D+0+3≤R;omega)

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open NativeLiteralSliceEqual
open NativeParseInfo (leaf flag)
open NativeContextRead (base)
open Boot (schedule)

variable {p D C H q R tag : ℕ} {m : ℕ → ℕ} {a : ParseSymbol}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {masks : List (Finset ParseSymbol)} {S : Finset ParseSymbol}

theorem Cells.split {xs ys : List ℕ} (h : Cells m D (xs++ys)) :
    Cells m D xs ∧ Cells m (D+xs.length) ys := by
  constructor
  · intro i hi
    have h' : i < (xs++ys).length := by simp;omega
    rw [h i h',getElem!_pos (xs++ys) _ h',getElem!_pos xs _ hi,List.getElem_append_left hi]
  · intro i hi
    have h' : xs.length+i < (xs++ys).length := by simp;omega
    rw [Nat.add_assoc,h _ h',getElem!_pos (xs++ys) _ h',getElem!_pos ys _ hi,
      List.getElem_append_right (by omega)]
    simp

theorem pair_shelf (low : 128 ≤ p) (start : p ≤ D) (stop : D+10 ≤ q) (hi : pos C p+18 ≤ q)
    (lim : q ≤ R) (raw : a.spell.length=1)
    (small : name a+1<R) (decode : inv (name a)=a)
    (small' : name (.power a 1)+1<R) (decode' : inv (name (.power a 1))=.power a 1)
    (rows : Cells m D (headers p C))
    (cache : Cells m (pos C p) (summaries (name a) (name (.power a 1)) (flag (.half S) (.power a 1))))
    (rest : Shelf p R H q tag name inv m (D+10) [.power a 1] (schedule masks)) :
    Shelf p R H q tag name inv m D [a] (schedule (S::masks)) := by
  have h1 : Cells m D ((row p C .runs).words ++ (row p (C+9) (.half S)).words) := rows
  have h2 : Cells m (base C p+10) ((leaf (name a) 1 0).words ++
    (leaf (name (.power a 1)) 1 (flag (.half S) (.power a 1))).words) := cache
  obtain ⟨r1,r2⟩ := h1.split
  obtain ⟨c1,c2⟩ := h2.split
  change Cells m (base C p+10+9) _ at c2
  rw [show base C p+10+9=base (C+9) p+10 by unfold base;omega] at c2
  unfold pos base at hi
  obtain ⟨t1,o1,d1⟩ := tip_row (op:=.runs) low start (by omega) (by unfold base;omega)
    lim raw small decode r1 c1
  obtain ⟨t2,o2,d2⟩ := tip_row (D:=D+5) (op:=.half S) low (by omega) (by omega)
    (by unfold base;omega) lim (raw_power raw) small' decode' r2 c2
  refine .step start t1 o1 (d1 ▸ Nat.zero_le _) (.step (by omega) t2 o2 (d2 ▸ Nat.zero_le _) ?_)
  exact rest

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open NativeLiteralSliceEqual
open Boot (schedule)
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def cost (n : ℕ) := 36*n+4
def desc (D n : ℕ) : Descriptor := ⟨endAt D n+1,D,endAt D n⟩

structure Ran (p D C H q R x : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (a : ParseSymbol) (masks : List (Finset ParseSymbol)) (s t : NatState) : Prop where
  shelf : ∀ m, Region D (endAt D masks.length+3) t.mem m →
    Region (pos C p) (pos C p+18*masks.length) t.mem m →
    Shelf p R H q (endAt D masks.length) name inv m D [a] (schedule masks)
  raw : t.mem (endAt D masks.length+1)=x
  sentinel : t.mem (endAt D masks.length+2)=0
  inp : t.input=s.input
  out : t.output=s.output
  same : ∀ j, 11 ≤ j → (j<D ∨ endAt D masks.length+3 ≤ j) →
    (j<pos C p ∨ pos C p+18*masks.length ≤ j) → t.mem j=s.mem j

variable {p D C H n id N M stride x R q : ℕ} {s t u : NatState}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {a : ParseSymbol}
  {masks : List (Finset ParseSymbol)} {S : Finset ParseSymbol}

theorem test_ok (arg : Args p D C n id N M stride x s) (h : Space R q p D C n N M stride x) :
    (Expr.lit 0).small R s.mem ∧ (reg 3).small R s.mem := by
  have lo := h.low
  have start := h.floor
  have rows := h.rows
  have cache := h.cache
  have fit := h.fit
  exact ⟨(by omega : 0<R),.inl (by decide),show s.mem 3<R by rw [arg.rounds];omega⟩

theorem seed_step (arg : Args p D C (n+1) id N M stride x s) (h : Space R q p D C (n+1) N M stride x)
    (run : BEval R body s 35 t) (tail : BEval R seed t (cost n) u) :
    BEval R seed s (cost (n+1)) u := by
  unfold seed at tail ⊢
  generalize hc : cost n = k0 at tail
  cases tail with
  | @seq _ _ _ v _ k l loop post =>
    have next := Executes.more (a:=.lit 0) (b:=reg 3) (test_ok arg h)
      (show 0 < s.mem 3 by rw [arg.rounds];omega) run loop
    rw [show cost (n+1)=1+35+k+l by unfold cost at hc ⊢;omega]
    exact .seq next post

theorem seed_last (arg : Args p D C 0 (name a) N M stride x s)
    (h : Space R q p D C 0 N M stride x) (small : name a<stride) (decode : inv (name a)=a) :
    ∃ t, BEval R seed s (cost 0) t ∧ Ran p D C H q R x name inv a [] s t := by
  obtain ⟨t,ev,b⟩ := close_run arg h small
  have stop : BEval R (.whileLt 0 (reg 3) body) s 1 s :=
    .stop (test_ok arg h) (show s.mem 3≤0 by rw [arg.rounds])
  obtain ⟨l,f,r,c,lim,k,nf,ms,mf,raw,sp⟩ := h
  have term : Terminal R q D name inv [a] t.mem :=
    ⟨by omega,by omega,le_refl _,b.cells 0 (by simp),by simpa [Names] using And.intro (by omega : name a+1<R) decode⟩
  refine ⟨t,.seq (m:=1) (n:=3) stop ev,?_,b.cells 1 (by simp),b.cells 2 (by simp),b.inp,b.out,
    fun i _ sep _ => b.keep i sep⟩
  intro m fr _
  exact .last f ⟨term.low,term.high,term.single,(fr D le_rfl (by simp [endAt])).trans term.stored,term.names⟩

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open Boot (schedule)
open NativeParseInfo (flag)

variable {p D C H B N M stride x R q : ℕ} {s : NatState}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {a : ParseSymbol}
  {masks : List (Finset ParseSymbol)}

theorem seed_run (arg : Args p D C masks.length (name a) N M stride x s)
    (h : Space R q p D C masks.length N M stride x)
    (key : Meta stride N name inv s.mem M a masks) (raw : a.spell.length=1) :
    ∃ t, BEval R seed s (cost masks.length) t ∧ Ran p D C H q R x name inv a masks s t := by
  induction masks generalizing p D C M s a with
  | nil => exact seed_last arg h key.current.1 key.current.2
  | cons S masks ih =>
    rw [List.length_cons] at arg h ⊢
    cases key with
    | step small dec dict mask tail =>
      have small' := tail.current.1
      have dec' := tail.current.2
      obtain ⟨u,ev,args,row,cache,inp,out,fr⟩ := body_run arg h small small' (bit_small _ _) dict mask
      have next := h.step
      have lo := h.low
      have st := h.floor
      have rows := h.rows
      have sum := h.cache
      have fit := h.fit
      have nt := h.next
      have nf := h.nextFit
      have ms := h.masks
      have ne : pos (C+18) p = pos C p+18 := by unfold pos NativeContextRead.base;omega
      have later := tail.frame (m':=u.mem) nt (by omega) (fun j hj =>
        fr _ (by omega) (.inr (by omega)) (.inr (by omega)))
      obtain ⟨t,ev',g⟩ := ih args next later (raw_power raw)
      have end' : endAt D (masks.length+1)=endAt (D+10) masks.length := by unfold endAt;omega
      have low : 128 ≤ pos C p := by omega
      have r : Cells t.mem D (headers p C) := by
        intro i hi
        change i<10 at hi
        exact (g.same _ (by omega) (.inl (by omega)) (.inl (by omega))).trans (row i hi)
      have c : Cells t.mem (pos C p) (summaries (name a) (name (.power a 1)) (flag (.half S) (.power a 1))) := by
        intro i hi
        change i<18 at hi
        exact (g.same _ (by omega) (.inr (by unfold endAt;omega)) (.inl (by omega))).trans (cache i hi)
      refine ⟨t,seed_step arg h ev ev',?_⟩
      constructor
      · intro m rf cf
        rw [List.length_cons,end'] at rf ⊢
        rw [List.length_cons] at cf
        refine pair_shelf (C:=C) lo st (by omega) (by omega) fit raw (by omega) dec (by omega) dec' ?_ ?_ (g.shelf m ?_ ?_)
        · intro i hi
          change i < 10 at hi
          exact (rf _ (by omega) (by unfold endAt;omega)).trans (r i hi)
        · intro i hi
          change i < 18 at hi
          exact (cf _ (by omega) (by omega)).trans (c i hi)
        · exact fun j lj hj => rf j (by omega) hj
        · exact fun j lj hj => cf j (by omega) (by omega)
      · rw [List.length_cons,end'];exact g.raw
      · rw [List.length_cons,end'];exact g.sentinel
      · exact g.inp.trans inp
      · exact g.out.trans out
      · intro j hj outside cc
        rw [List.length_cons,end'] at outside
        rw [List.length_cons] at cc
        unfold endAt at outside
        exact (g.same _ hj (by unfold endAt;omega) (by omega)).trans (fr j hj (by omega) (by omega))

theorem singleton_payload (arg : Args p D C masks.length (name (.letter x)) N M stride x s)
    (h : Space R q p D C masks.length N M stride x)
    (key : Meta stride N name inv s.mem M (.letter x) masks) (positive : 0 < B) :
    ∃ t, BEval R seed s (36*masks.length+4) t ∧
      Payload p R H q B (schedule masks) name inv t.mem (desc D masks.length) [x] ∧
      t.input=s.input ∧ t.output=s.output ∧
      ∀ j, 128 ≤ j → (j<D ∨ endAt D masks.length+3 ≤ j) →
        (j<pos C p ∨ pos C p+18*masks.length ≤ j) → t.mem j=s.mem j := by
  obtain ⟨t,ev,g⟩ := seed_run (H:=H) arg h key rfl
  have floor := h.floor
  have rows := h.rows
  have cache := h.cache
  refine ⟨t,ev,⟨positive,?_,?_,?_,?_,?_,g.shelf _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩,g.inp,g.out,fun j hj => g.same j (by omega)⟩
  · change p ≤ D+10*masks.length+1;omega
  · change D+10*masks.length+1+1 < q;omega
  · intro i hi
    change i ≤ 1 at hi
    interval_cases i
    · exact g.raw
    · exact g.sentinel
  · change D < q;omega
  · change D+10*masks.length < q;omega

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM

variable {p D C L K G R H q B b i : ℕ} {T : Corpus}
  {m m' : ℕ → ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {masks : List (Finset ParseSymbol)}

theorem Spare.pool (s : Spare p D C L K R H q B b masks name inv m T) :
    Pool p R H q B b (schedule masks) name inv m T :=
  s m (fun _ _ _ _ _ => rfl)

theorem open_spare (h : Pool G R H q B b (schedule masks) name inv m T)
    (gap : slot b T.size+4 ≤ p) (start : p ≤ D) (rows : D ≤ L)
    (between : L ≤ pos C p) (left : pos C p ≤ K) (right : K ≤ G) :
    Spare p D C L K R H q B b masks name inv m T := by
  intro m' free
  have lo := h.low
  have hi := h.high
  unfold slot at gap
  have fr : Region G q m m' := fun j lj hj =>
    free _ (by omega) hj (.inr (by omega)) (.inr (by omega))
  have same (j : ℕ) (lj : 128 ≤ j) (hj : j < p) : m' j = m j :=
    free j lj (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨lo,gap,by omega,h.fits,h.depth,h.bound,h.size,
    (same b lo (by omega)).trans h.n,(same (b+1) (by omega) (by omega)).trans h.passes,
    (same (b+2) (by omega) (by omega)).trans h.temp,(same (b+3) (by omega) (by omega)).trans h.limit,?_⟩
  intro j hj
  obtain ⟨v,old,g⟩ := h.entry j hj
  refine ⟨v,?_,(g.frame fr).lower (by omega)⟩
  unfold installed slot
  rw [same (b+4+4*j) (by omega) (by omega),
    same (b+4+4*j+1) (by omega) (by omega),same (b+4+4*j+2) (by omega) (by omega),
    same (b+4+4*j+3) (by omega) (by omega)]
  exact old

def reset (d : ℕ) (m m' : ℕ → ℕ) (j : ℕ) := if d ≤ j ∧ j < d+4 then m j else m' j

theorem reset_old {d j : ℕ} (lo : d ≤ j) (hi : j < d+4) : reset d m m' j = m j :=
  if_pos ⟨lo,hi⟩

theorem reset_new {d j : ℕ} (sep : j < d ∨ d+4 ≤ j) : reset d m m' j = m' j :=
  if_neg (by omega)

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

theorem commit_room : commit.room := by simp [commit,blast,Cmd.room,Expr.need]
theorem initialize_room : initializeWord.room := ⟨seed_room,commit_room⟩

variable {d R D z : ℕ} {s : NatState}
theorem commit_run (low : 128 ≤ d) (hi : d+4 ≤ R) (small : D<R) (sm : z+1<R)
    (dest : s.mem 11=d) (rows : s.mem 12=D) (tag : s.mem 13=z) :
    ∃ t, BEval R commit s 4 t ∧ installed t.mem d 1 ⟨z+1,D,z⟩ ∧
      Changed d s.mem t.mem ∧ t.input=s.input ∧ t.output=s.output := by
  have base := register (by decide) dest (by omega : d<R)
  have top := register (by decide) tag (by omega : z<R)
  have one := literal (s:=s) (by omega : 1<R)
  have vals : List.Forall₂ (Valued R s) [1,reg 13+1,reg 12,reg 13] [1,z+1,D,z] :=
    .cons one (.cons (top.add one) (.cons (register (by decide) rows small) (.cons top .nil)))
  obtain ⟨t,ev,res⟩ := blast_run (i:=0) (t:=s) base vals (fun _ _ => rfl) low hi
  exact ⟨t,ev,⟨res.cells 0 (by simp),res.cells 1 (by simp),res.cells 2 (by simp),
    res.cells 3 (by simp)⟩,res.keep,res.inp,res.out⟩

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM

variable {p D C L K G R H q B b i x : ℕ} {T : Corpus}
  {s t u : NatState} {m : ℕ → ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {masks : List (Finset ParseSymbol)}

theorem Ran.payload (r : Ran p D C H q R x name inv (.letter x) masks s t)
    (positive : 0<B) (start : p ≤ D) (hi : endAt D masks.length+3 ≤ q)
    (rows : Region D (endAt D masks.length+3) t.mem m)
    (cache : Region (pos C p) (pos C p+18*masks.length) t.mem m) :
    Payload p R H q B (schedule masks) name inv m (desc D masks.length) [x] := by
  refine ⟨positive,?_,?_,?_,?_,?_,r.shelf m rows cache⟩
  · change p ≤ D+10*masks.length+1;omega
  · change endAt D masks.length+1+1<q;omega
  · intro j hj
    change j ≤ 1 at hj
    interval_cases j
    · exact (rows (endAt D masks.length+1) (by unfold endAt;omega) (by omega)).trans r.raw
    · exact (rows (endAt D masks.length+2) (by unfold endAt;omega) (by omega)).trans r.sentinel
  · change D < q;unfold endAt at hi;omega
  · change endAt D masks.length<q;omega

theorem Spare.update (pool : Spare p D C L K R H q B b masks name inv s.mem T)
    (handle : i<T.size) (start : p ≤ D) (rows : endAt D masks.length+3 ≤ L)
    (between : L ≤ pos C p) (cache : pos C p+18*masks.length ≤ K) (space : K ≤ q)
    (r : Ran p D C H q R x name inv (.letter x) masks s t)
    (write : installed u.mem (slot b i) 1 (desc D masks.length))
    (diff : Changed (slot b i) t.mem u.mem) :
    Spare p (endAt D masks.length+3) (C+18*masks.length) L K R H q B b masks name inv
      u.mem (T.set i [x] handle) := by
  intro m' free
  have lo := pool.pool.low
  have gap := pool.pool.gap
  have size := pool.pool.size
  have left : 128 ≤ slot b i := by unfold slot;omega
  have right : slot b i+4 ≤ p := by unfold slot at gap ⊢;omega
  have offset : pos (C+18*masks.length) p=pos C p+18*masks.length := by
    unfold pos NativeContextRead.base;omega
  have base : D ≤ endAt D masks.length := by unfold endAt;omega
  let prev := reset (slot b i) s.mem m'
  have old : Free p D C L K q s.mem prev := by
    intro j lj hj h1 h2
    by_cases inside : slot b i ≤ j ∧ j < slot b i+4
    · exact reset_old inside.1 inside.2
    have sep : j<slot b i ∨ slot b i+4≤j := by omega
    exact (reset_new sep).trans ((free j lj hj (by omega) (by omega)).trans
      ((diff j sep).trans (r.same j (by omega) (by omega) (by omega))))
  have ok : Payload p R H q B (schedule masks) name inv prev (desc D masks.length) [x] := by
    apply r.payload (by omega) start (by omega)
    · intro j lj hj
      have sep : slot b i+4 ≤ j := by omega
      exact (reset_new (.inr sep)).trans ((free j (by omega) (by omega) (.inl hj) (.inl (by omega))).trans
        (diff j (.inr sep)))
    · intro j lj hj
      have sep : slot b i+4 ≤ j := by omega
      exact (reset_new (.inr sep)).trans ((free j (by omega) (by omega) (.inr (by omega)) (.inl (by omega))).trans
        (diff j (.inr sep)))
  have same : ∀ j, slot b i ≤ j → j < slot b i+4 → m' j=u.mem j :=
    fun j lj hj => free j (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
  refine (pool prev old).replace handle ok ?_ (fun j hj => (reset_new hj).symm)
  unfold installed
  rw [same _ (by omega) (by omega),same (slot b i+1) (by omega) (by omega),
    same (slot b i+2) (by omega) (by omega),same (slot b i+3) (by omega) (by omega)]
  exact write

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM

variable {p D C L K G R H q B b i x N M stride : ℕ} {T : Corpus}
  {s t u : NatState} {m : ℕ → ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {masks : List (Finset ParseSymbol)}

theorem initialize_run
    (pool : Spare p D C L K R H q B b masks name inv s.mem T) (handle : i<T.size)
    (rows : endAt D masks.length+3 ≤ L) (between : L ≤ pos C p)
    (cache : pos C p+18*masks.length ≤ K) (space : K ≤ q)
    (arg : Args p D C masks.length (name (.letter x)) N M stride x s)
    (h : Space R q p D C masks.length N M stride x)
    (key : Meta stride N name inv s.mem M (.letter x) masks)
    (dest : Dest (slot b i) D masks.length s) :
    ∃ t, BEval R initializeWord s (36*masks.length+8) t ∧
      Spare p (endAt D masks.length+3) (C+18*masks.length) L K R H q B b masks name inv
        t.mem (T.set i [x] handle) ∧
      t.input=s.input ∧ t.output=s.output ∧
      ∀ j, 128 ≤ j → (j<slot b i ∨ slot b i+4≤j) →
        (j<D ∨ endAt D masks.length+3 ≤ j) →
        (j<pos C p ∨ pos C p+18*masks.length ≤ j) → t.mem j=s.mem j := by
  obtain ⟨u,e1,r⟩ := seed_run (H:=H) arg h key rfl
  have low := pool.pool.low
  have gap := pool.pool.gap
  have left : 128 ≤ slot b i := by unfold slot;omega
  have right : slot b i+4 ≤ p := by unfold slot at gap ⊢;omega
  have base : D ≤ endAt D masks.length := by unfold endAt;omega
  have start := h.floor
  have fit := h.fit
  have fr : ∀ j, 11 ≤ j → j < 128 → u.mem j=s.mem j :=
    fun j lj hj => r.same _ lj (.inl (by omega)) (.inl (by omega))
  obtain ⟨v,e2,write,diff,inp,out⟩ := commit_run left (by omega : slot b i+4 ≤ R)
    (by omega : D<R) (by omega : endAt D masks.length+1<R)
    ((fr 11 (by decide) (by decide)).trans dest.dest)
    ((fr 12 (by decide) (by decide)).trans dest.rows)
    ((fr 13 (by decide) (by decide)).trans dest.tag)
  exact ⟨v,.seq (m:=cost masks.length) (n:=4) e1 e2,
    pool.update handle start rows between cache space r write diff,
    inp.trans r.inp,out.trans r.out,
    fun j lj sep rj cj => (diff j sep).trans (r.same j (by omega) rj cj)⟩

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open StaticErrataOracleIndex (Corpus wordAt)

theorem clone_room : clone.room := by simp [clone,mirror,address,Cmd.room,Expr.need]

variable {b d src n R i j : ℕ} {s t : NatState}

theorem address_ok (p : s.mem 16=b) (h : s.mem i=j) (idx : i<64) (ok : slot b j < R) :
    Valued R s (address i) (slot b j) := by
  unfold slot at ok
  exact ((register (by decide) p (by omega : b<R)).add (literal (by omega : 4<R))).add
    ((literal (by omega : 4<R)).mul (register idx h (by omega : j<R)))

theorem mirror_run (low : 128 ≤ src) (dest : 128 ≤ d)
    (sd : Valued R s (address 17) src) (dd : Valued R s (address 18) d)
    (sep : src = d ∨ src+n ≤ d ∨ d+n ≤ src)
    (fits : d+n ≤ R) (small : ∀ j<n,s.mem (src+j)<R) :
    ∃ t, BEval R (mirror n) s n t ∧ Mirror src d n s t := by
  induction n with
  | zero => exact ⟨s,.skip _,rfl,rfl,by simp,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,ev,g⟩ := ih (by omega) (by omega) (fun j hj => small j (by omega))
    have keep (j : ℕ) (hj : j < 64) : t.mem j=s.mem j := g.same j (.inl (by omega))
    have ptr := (dd.add (literal (by omega : n<R))) t keep
    have read := (sd.add (literal (by omega : n<R))) t keep
    have val : (Expr.load (address 17+.lit n)).eval t.mem=s.mem (src+n) :=
      (congrArg t.mem read.2).trans (g.same _ (by omega))
    let u := t.put (d+n) (s.mem (src+n))
    have last : BEval R (.store (address 18+.lit n) (.load (address 17+.lit n))) t 1 u := by
      unfold u
      conv_rhs => rw [←ptr.2,←val]
      exact .store ptr.1 (.inr (by rw [ptr.2];omega))
        ⟨read.1,.inr (by rw [read.2];omega),by rw [read.2,g.same _ (by omega)];exact small n (by omega)⟩
    refine ⟨u,.seq ev last,g.inp,g.out,?_,?_⟩
    · intro j hj
      by_cases eq : j=n
      · subst j;simp [u,NatState.put]
      · exact (Function.update_of_ne (by omega : d+j ≠ d+n) _ _).trans (g.copied j (by omega))
    · intro j hj
      exact (Function.update_of_ne (by omega : j ≠ d+n) _ _).trans (g.same j (by omega))

end DynApproxIdx.Main.StringDrivers.Seed

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open StaticErrataOracleIndex (Corpus wordAt)

variable {p D C L K R H q B b i j : ℕ} {T : Corpus}
  {s t : NatState} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {masks : List (Finset ParseSymbol)} {ops : List FragmentPass}

theorem PoolCopy (pool : Pool p R H q B b ops name inv s.mem T)
    (from' : j ≤ T.size) (to' : i < T.size)
    (cp : Mirror (slot b j) (slot b i) 4 s t) :
    Pool p R H q B b ops name inv t.mem (T.set i (wordAt T j) to') := by
  obtain ⟨e,old,pay⟩ := pool.entry j from'
  refine pool.replace to' pay ?_ cp.same
  exact ⟨(cp.copied 0 (by decide)).trans old.1,(cp.copied 1 (by decide)).trans old.2.1,
    (cp.copied 2 (by decide)).trans old.2.2.1,(cp.copied 3 (by decide)).trans old.2.2.2⟩

theorem clone_run (pool : Pool p R H q B b ops name inv s.mem T)
    (from' : j ≤ T.size) (to' : i < T.size)
    (base : s.mem 16=b) (source : s.mem 17=j) (target : s.mem 18=i) :
    ∃ t, BEval R clone s 4 t ∧ Mirror (slot b j) (slot b i) 4 s t ∧
      Pool p R H q B b ops name inv t.mem (T.set i (wordAt T j) to') := by
  have lo := pool.low
  have gap := pool.gap
  have fits := pool.fits
  have hi := pool.high
  unfold slot at gap
  have sd := address_ok base source (by decide) (by unfold slot;omega : slot b j<R)
  have dd := address_ok base target (by decide) (by unfold slot;omega : slot b i<R)
  obtain ⟨e,old,pay⟩ := pool.entry j from'
  have small : ∀ k < 4,s.mem (slot b j+k)<R := by
    intro k hk
    have len := pay.size
    have bound := pool.bound
    have last := pay.stop
    have row := pay.root
    have tag := pay.top
    obtain ⟨a,c,d,f⟩ := old
    interval_cases k <;> first | omega | (rw [Nat.add_zero];omega)
  obtain ⟨t,ev,g⟩ := mirror_run (by unfold slot;omega) (by unfold slot;omega)
    sd dd (by unfold slot;omega) (by unfold slot;omega) small
  exact ⟨t,ev,g,PoolCopy pool from' to' g⟩

theorem Spare.copy (pool : Spare p D C L K R H q B b masks name inv s.mem T)
    (floor : p ≤ D) (from' : j ≤ T.size) (to' : i < T.size)
    (cp : Mirror (slot b j) (slot b i) 4 s t) :
    Spare p D C L K R H q B b masks name inv t.mem (T.set i (wordAt T j) to') := by
  intro m' free
  have gap := pool.pool.gap
  have lo := pool.pool.low
  have high := pool.pool.high
  have cache : p ≤ pos C p := by unfold pos NativeContextRead.base;omega
  unfold slot at gap
  let prev := reset (slot b i) s.mem m'
  have old : Free p D C L K q s.mem prev := by
    intro k lk hk h1 h2
    by_cases inside : slot b i ≤ k ∧ k < slot b i+4
    · exact reset_old inside.1 inside.2
    have sep : k<slot b i ∨ slot b i+4≤k := by omega
    exact (reset_new sep).trans ((free k lk hk h1 h2).trans (cp.same k sep))
  have earlier := pool prev old
  have mir : Mirror (slot b j) (slot b i) 4 {s with mem:=prev} {s with mem:=m'} := by
    refine ⟨rfl,rfl,?_,fun k hk => (reset_new hk).symm⟩
    intro k hk
    change m' (slot b i+k)=prev (slot b j+k)
    apply Eq.trans (free _ (by unfold slot;omega) (by unfold slot;omega)
      (.inl (by unfold slot;omega)) (.inl (by unfold slot;omega)))
    apply Eq.trans (cp.copied k hk)
    exact (old _ (by unfold slot;omega) (by unfold slot;omega)
      (.inl (by unfold slot;omega)) (.inl (by unfold slot;omega))).symm
  exact PoolCopy earlier from' to' mir

end DynApproxIdx.Main.StringDrivers.Seed

open DynApproxIdx.Main.StringDrivers.Seed

theorem solution : DynApproxIdx.Main.StringDrivers.Seed.InstallSpec := by
  refine ⟨initialize_room,clone_room,?_⟩
  intro R H q B b p D C L K masks name inv T s
  refine ⟨fun _ => open_spare,?_,?_⟩
  · intro i x N M stride handle pool
    exact initialize_run pool handle
  · intro i j handle source pool base src dst
    obtain ⟨t,ev,cp,valid⟩ := clone_run pool source handle base src dst
    exact ⟨t,ev,cp,valid,fun lo prev => prev.copy lo source handle cp⟩
