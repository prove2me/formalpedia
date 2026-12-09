-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_fragment_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:19:11.389789+00:00
-- url     : https://prove2.me/submissions/56dd7151-0dab-4369-ae1a-aaec8b35f925

import Definitions.hex_92.hex_26.Def_DynApproxIdx_Main_NativeFragmentEndpoint
import Theorems.hex_76.hex_7c.Thm_DynApproxIdx_Main_native_retained_parse_contexts
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.MeasuredParseEndpoints (Info info runPrefix)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private structure Frame (q : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  out : d.output=s.output
  atCell : ∀j,j∉NativeFragmentEndpoint.scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j

private theorem Frame.refl {q s} : Frame q s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩

private theorem Frame.trans {q s u d} (a : Frame q s u) (b : Frame q u d) : Frame q s d :=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rng=>(b.atCell j nr rng).trans (a.atCell j nr rng)⟩

private theorem Frame.put {q} (s : NatState) {r : ℕ} (allowed : r∈NativeFragmentEndpoint.scratch) (v : ℕ) : Frame q s (s.put r v) := by
  refine ⟨rfl,rfl,?_⟩;intro j nj _;have diff : j≠r := fun eq=>nj (eq ▸ allowed)
  simp [NatState.put,Function.update_of_ne diff]

private theorem Frame.heap {q s d} (f : Frame q s d) (j : ℕ) (lo : 128 ≤ j) (hi : j<q) : d.mem j=s.mem j := by
  exact f.atCell _ (by simp [NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega) (Or.inl (by omega))

private theorem Frame.saved {q s d} (f : Frame q s d) (lo : 128 ≤ q) {i : ℕ} (small : i<64) (nr : i∉NativeFragmentEndpoint.scratch) : d.mem i=s.mem i :=
  f.atCell i nr (Or.inl (by omega))

private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : Frame q s d) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f.heap (p+5) (by omega) (by omega)];exact ia h1
    · rw [f.heap (p+6) (by omega) (by omega)];exact ib h2

private theorem accReg {R q p a j} {s : NatState} (bound : j<64) (v : ℕ) (ok : accumulator R q s.mem p a) : accumulator R q (s.put j v).mem p a := by
  cases a with
  | none => exact ok
  | some x =>
    obtain ⟨lo,hi,row,region⟩:=ok
    refine ⟨lo,hi,storedFrame row ?_,region⟩
    intro i low _;simp [NatState.put,Function.update_of_ne (by omega : i≠j)]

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

private theorem parentsLimited (op : FragmentPass) (xs : List ParseSymbol) : (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    change (runLevel xs).length ≤ xs.length
    simp only [runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns];cases h : parseRuns xs with
      | nil => simp
      | cons a rest => obtain ⟨y,k⟩:=a;rw [h] at ih;by_cases eq : x=y <;> simp [eq] at * <;> omega
  | half L =>
    change (halfLevel L xs).length ≤ xs.length
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih => rw [halfLevel,if_pos hit];simp only [List.length_cons];omega
    | case4 x y xs miss ih => rw [halfLevel,if_neg miss];simp only [List.length_cons] at *;omega

private theorem prefixLimited (xs : List ParseSymbol) : runPrefix xs ≤ xs.length := (List.takeWhile_sublist _).length_le

private theorem cropBudget {R name xs ys} (budget : Budget R name xs) (sub : ys.Sublist xs) : Budget R name ys :=
  ⟨lt_of_le_of_lt sub.length_le budget.count,lt_of_le_of_lt (sub.flatMap ParseSymbol.spell).length_le budget.raw,
    fun _ h=>budget.names _ (sub.subset h),fun _ h _ j=>budget.faithful _ (sub.subset h) _ (sub.subset j)⟩

private theorem boundEnc {R : ℕ} (op : FragmentPass) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) (big : 1<R) (budget : Budget R name xs) : Bounds R (numeric op name xs) := by
  have named (o : Option ParseSymbol) (mem : ∀u∈o,u∈xs) : ((o.map (fun x=>name x+1)).getD 0)<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>exact budget.names a (mem a rfl)
  have bit (o : Option ParseSymbol) : (o.map (flag op)).getD 0<R := by
    cases o with
    | none=>change 0<R;omega
    | some a=>cases op with
      | runs=>change 0<R;omega
      | half L=>change (if a∈L then 1 else 0)<R;split <;> omega
  have n:=budget.count
  have raw:=budget.raw
  have p:=parentsLimited op xs
  have lead:=prefixLimited xs
  have trail:=prefixLimited xs.reverse
  rw [List.length_reverse] at trail
  have f:=named xs.head? (fun _ h=>List.mem_of_mem_head? h)
  have l:=named xs.getLast? (fun _ h=>List.mem_of_mem_getLast? h)
  intro j hj
  simp only [numeric,NativeParseInfo.encode,info,Summary.words,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact bit _ | omega

private theorem plus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e+f) (x+y) :=
  ⟨by change e.eval s.mem+f.eval s.mem=_;rw [a.1,b.1],a.2,b.2⟩
private theorem record {R q} (s:NatState) (x:Summary) (acc:accumulator R q s.mem (s.mem 40) (some x)) (bd:Bounds R x)
    (j y:ℕ) (atY:x.words[j]?=some y) : Value R s (cell 40 (10+j)) y:=by
  obtain ⟨lo,cap,stored,_⟩:=acc
  obtain ⟨bound,equal⟩:=List.getElem?_eq_some_iff.mp atY
  have tight:j<9:=by simpa [Summary.words] using bound
  have val:=stored j bound
  apply vc s 40 (10+j) _ y (by decide) rfl lo (by omega) _ (bd _ (List.mem_of_getElem? atY))
  simpa only [Nat.add_assoc,List.getElem!_eq_getElem?_getD,atY,Option.getD_some] using val
private theorem free {q} (s:NatState) (r v:ℕ) (h:r∈NativeFragmentEndpoint.scratch):Frame q s (s.put r v):=Frame.put s h v

private def action (rev:Bool) (mode:Pass) (a:Option Summary):ℕ×ℕ:=
  match a with
  | none=>(0,0)
  | some a=>
    let id:=if rev then a.last else a.first
    match mode with
    | .runs=>(id,if rev then a.trailing else a.leading)
    | .pairs=>if (if rev then 0<a.lastSide else a.firstSide<1) then (id,1) else (0,0)
private def Assign2 (s:NatState) (r a t b:ℕ) := (s.put r a).put t b
private theorem putPair {R q} (s:NatState) (e f:Expr) (x y:ℕ) (fe:Value R s e x) (sf:Value R (s.put 47 x) f y) :
    BEval R (block 47 e 48 f) s 2 (Assign2 s 47 x 48 y) ∧ Frame q s (Assign2 s 47 x 48 y) :=
  ⟨.seq (setV 47 fe) (setV 48 sf),Frame.trans (free s 47 x (by decide)) (free _ 48 y (by decide))⟩
private theorem should {R s e f x y} (a:Value R s e x) (b:Value R s f y) :
    e.small R s.mem ∧ f.small R s.mem:=⟨a.2,b.2⟩
private theorem takeYes {R s e f x y} (a:Value R s e x) (b:Value R s f y) (small:x<y) :
    e.eval s.mem<f.eval s.mem:=by rwa [a.1,b.1]
private theorem takeNo {R s e f x y} (a:Value R s e x) (b:Value R s f y) (small:y ≤ x) :
    f.eval s.mem ≤ e.eval s.mem:=by rwa [a.1,b.1]
private def Checked (R q:ℕ) (cmd:Cmd) (s d:NatState) (budget:ℕ) : Prop :=
  ∃n,n ≤ budget ∧ BEval R cmd s n d ∧ Frame q s d
private theorem branchYes {R q s d e f x y t g n} (a:Value R s e x) (b:Value R s f y) (small:x<y) (exec:Checked R q t s d n) :
    Checked R q (.ifLt e f t g) s d (1+n):=by
  obtain ⟨i,hi,go,frame⟩:=exec;exact ⟨1+i,by omega,.yes (should a b) (takeYes a b small) go,frame⟩
private theorem branchNo {R q s d e f x y t g n} (a:Value R s e x) (b:Value R s f y) (small:y ≤ x) (exec:Checked R q g s d n) :
    Checked R q (.ifLt e f t g) s d (1+n):=by
  obtain ⟨i,hi,go,frame⟩:=exec;exact ⟨1+i,by omega,.no (should a b) (takeNo a b small) go,frame⟩
private theorem link {R q s m d x y a b} (one:Checked R q x s m a) (two:Checked R q y m d b) :
    Checked R q (.seq x y) s d (a+b):=by
  obtain ⟨l,hl,e,f⟩:=one;obtain ⟨r,hr,g,h⟩:=two;exact ⟨l+r,by omega,.seq e g,f.trans h⟩
private theorem weak {R q s d c a b} (ok:Checked R q c s d a) (le:a ≤ b):Checked R q c s d b:=by
  obtain ⟨n,h,exec,frame⟩:=ok;exact ⟨n,h.trans le,exec,frame⟩
private theorem assign {R q s e x} (r:ℕ) (ok:r∈NativeFragmentEndpoint.scratch) (a:Value R s e x) :
    Checked R q (.set r e) s (s.put r x) 1:=⟨1,le_rfl,setV r a,free s r x ok⟩
private theorem pairChecked {R q s e f x y} (a:Value R s e x) (b:Value R (s.put 47 x) f y):
    Checked R q (block 47 e 48 f) s (Assign2 s 47 x 48 y) 2:=⟨2,le_rfl,putPair s e f x y a b⟩
private theorem setActive {R q} (s:NatState) (a:Summary) (rev:Bool) (f:Expr) (v:ℕ)
    (rec:accumulator R q s.mem (s.mem 40) (some a)) (bd:Bounds R a)
    (sf:Value R (s.put 47 (if rev then a.last else a.first)) f v) :
    Checked R q (setEdge rev f) s (Assign2 s 47 (if rev then a.last else a.first) 48 v) 2:=by
  apply pairChecked _ sf
  cases rev <;>first | exact record s a rec bd 3 a.first rfl | exact record s a rec bd 4 a.last rfl
private theorem stillAcc {R q} (s:NatState) (a:Option Summary) (x:ℕ) (rec:accumulator R q s.mem (s.mem 40) a) :
    accumulator R q (s.put 47 x).mem ((s.put 47 x).mem 40) a:=by
  rw [show (s.put 47 x).mem 40=s.mem 40 by simp [NatState.put]];exact accReg (by decide:47<64) _ rec
private theorem edgeBlock {R q} (mode:Pass) (rev:Bool) (a:Option Summary) (s:NatState) (big:1<R) (_cap:q+19<R)
    (acc:accumulator R q s.mem (s.mem 40) a) (bounds:∀x∈a,Bounds R x):
    let y:=action rev mode a
    Checked R q (readEdge mode rev) s (Assign2 s 47 y.1 48 y.2) 4:=by
  intro y
  have zero {t:NatState}:Checked R q (block 47 0 48 0) t (Assign2 t 47 0 48 0) 2:=pairChecked (lit (x:=0) t (show 0<R by omega)) (lit (x:=0) _ (show 0<R by omega))
  cases a with
  | none=>
    have no:s.mem 40=0:=acc
    exact weak (branchNo (lit (x:=0) s (show 0<R by omega)) (vr s 40 (by decide) no (by omega)) le_rfl zero) (show 1+2 ≤ 4 by decide)
  | some a=>
    have bx:=bounds a rfl
    have base:128 ≤ s.mem 40:=acc.1
    have read:=vr s 40 (by decide) rfl (show s.mem 40<R by have :=acc.2.1;omega)
    apply branchYes (n:=3) (lit (x:=0) s (show 0<R by omega)) read (by omega)
    cases mode with
    | runs=>
      apply weak (b:=3) _ (show 2 ≤ 3 by decide)
      apply setActive s a _ _ _ acc bx
      cases rev <;>first | exact record _ a (stillAcc s _ _ acc) bx 5 a.leading rfl | exact record _ a (stillAcc s _ _ acc) bx 6 a.trailing rfl
    | pairs=>
      cases rev with
      | false=>
        have test:=record s a acc bx 7 a.firstSide rfl
        by_cases take:a.firstSide<1
        · simp only [y,action,Bool.false_eq_true,if_false,if_true,take]
          exact branchYes test (lit s big) take (setActive s a false _ _ acc bx (lit _ big))
        · simp only [y,action,Bool.false_eq_true,if_false,take]
          exact branchNo test (lit s big) (by omega) zero
      | true=>
        have test:=record s a acc bx 8 a.lastSide rfl
        by_cases take:0<a.lastSide
        · simp only [y,action,if_true,take]
          exact branchYes (lit (x:=0) s (show 0<R by omega)) test take (setActive s a true _ _ acc bx (lit _ big))
        · simp only [y,action,if_false,if_true,take]
          exact branchNo (lit (x:=0) s (show 0<R by omega)) test (by omega) zero

private theorem someBudget {R op name xs} (big:1<R) (b:Budget R name xs):
    ∀z∈optionalSummary op name xs,Bounds R z:=by
  intro z hz
  by_cases nil:xs=[]
  · simp [optionalSummary,nil] at hz
  · have eq:z=numeric op name xs:=by symm;simpa [optionalSummary,nil] using hz
    exact eq ▸ boundEnc op name xs big b
private theorem nativeEdge (op:FragmentPass) (rev:Bool) (name:ParseSymbol→ℕ) (xs:List ParseSymbol) :
    action rev (kind op) (optionalSummary op name xs)=nameWord name (MeasuredParseEndpoints.descriptor op rev (info op xs)):=by
  cases xs with
  | nil=>cases op <;>cases rev <;>rfl
  | cons a xs=>
    have nz:(a::xs)≠[]:=by simp
    obtain ⟨b,hb⟩:∃b,(a::xs).getLast?=some b:=⟨(a::xs).getLast nz,List.getLast?_eq_some_getLast nz⟩
    cases op with
    | runs=>cases rev <;>simp [action,optionalSummary,numeric,NativeParseInfo.encode,MeasuredParseEndpoints.descriptor,info,kind,nameWord,hb]
    | half side=>
      by_cases ha:a∈side <;>by_cases last:b∈side <;>cases rev <;>
        simp [action,optionalSummary,numeric,NativeParseInfo.encode,MeasuredParseEndpoints.descriptor,info,kind,nameWord,flag,ha,hb,last]
private theorem amountArity (name:ParseSymbol→ℕ) (o:Option FragmentRow): (nameWord name o).2=(rowTokens o).length:=by
  cases o with
  | none=>rfl
  | some a=>rcases a with ⟨x,n⟩;simp [nameWord,rowTokens]
private theorem heldAtMost (op:FragmentPass) (rev:Bool) (xs:List ParseSymbol):fragmentHold op rev xs ≤ xs.length:=by
  have bound (p:ParseSymbol) (ys:List ParseSymbol):(takeInitial p ys).1 ≤ ys.length:=by
    induction ys with
    | nil=>simp [takeInitial]
    | cons a ys ih=>simp only [takeInitial,List.length_cons];split <;>simp_all
  cases xs with
  | nil=>simp [fragmentHold,clipFragmentEnd,rowTokens]
  | cons a xs=>
    cases op with
    | runs=>simpa [fragmentHold,clipFragmentEnd,rowTokens] using bound a xs
    | half S=>unfold fragmentHold;cases rev <;>by_cases yes:a∈S <;>simp [clipFragmentEnd,rowTokens,yes]
private def collected (rev:Bool) (xs:List ParseSymbol) (i:ℕ):=if rev then xs.take i else xs.drop i
private def count (rev:Bool) (xs:List ParseSymbol) (i:ℕ) :=if rev then i else xs.length-i
private def jump (rev:Bool) (i k:ℕ):=if rev then i-k else i+k
private theorem sideSlice (rev:Bool) (xs:List ParseSymbol) (i:ℕ) (inRange:i ≤ xs.length) :
    slice (!rev) xs (count rev xs i)=collected rev xs i:=by
  cases rev <;>simp [slice,count,collected,Nat.sub_sub_self inRange]
private theorem afterEdge (rev:Bool) (op:FragmentPass) (name:ParseSymbol→ℕ) (xs:List ParseSymbol) (i:ℕ) (lr:i ≤ xs.length):
    let select:=collected rev xs i;let edge:=nameWord name (NativeFragmentEndpoint.descriptor rev op xs i);let k:=edge.2;let n:=jump rev i k
    action rev (kind op) (optionalSummary op name select)=edge ∧ n ≤ xs.length ∧ (op.apply (xs.take n)).length=cut rev op xs i:=by
  intro select edge k n
  let empty:MeasuredSequence.Seq ParseSymbol Info:=none
  have ok:MeasuredSequence.Sound (MeasuredParseEndpoints.ops op) empty:=by simp [empty,MeasuredSequence.Sound]
  have des:=(measured_parse_fragment_endpoints op empty ok i).2.2.2.2.2.2
  constructor
  · rw [nativeEdge];congr 1
    cases rev with
    | false=>exact (des (xs.drop i)).1
    | true=>exact (des (xs.take i)).2
  · cases rev with
    | false=>
      have same:k=fragmentHold op false (xs.drop i):=amountArity name _
      change i+k ≤ xs.length ∧ (op.apply (xs.take (i+k))).length=lookupLeftCut op xs i
      rw [same];have short:=heldAtMost op false (xs.drop i);rw [List.length_drop] at short;exact ⟨by omega,rfl⟩
    | true=>
      have same:k=fragmentHold op true (xs.take i).reverse:=amountArity name _
      change i-k ≤ xs.length ∧ (op.apply (xs.take (i-k))).length=lookupRightCut op xs i
      rw [same];exact ⟨by omega,rfl⟩
private theorem nonzeroWords (decode:ℕ→ParseSymbol) (t:Bin):0<(word decode t).length:=by
  induction t <;>simp_all [word,List.length_append]

private theorem call {R C q p} (sem:SemanticContextReadSpec) (op:FragmentPass) (rev:Bool) (name:ParseSymbol→ℕ)
    (decode:ℕ→ParseSymbol) (t:Bin) (s:NatState) (amt:Expr) (n:ℕ) (low:128 ≤ q) (cap:q+19<R) (nf:n<R)
    (base:s.mem 36=C) (tmp:s.mem 37=q) (root:s.mem 44=p) (tree:treeAt R C q (fun a=>numeric op name (word decode a)) s.mem p t)
    (budget:Budget R name (word decode t)) (amount:Value R (s.put 38 p) amt n) :
    ∃ d,Checked R q (invoke (kind op) rev amt) s d (48*(height t+1)+4) ∧
        accumulator R q d.mem (d.mem 40) (optionalSummary op name (slice rev (word decode t) n)) ∧
        ∀j,j∉NativeContextRead.scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j:=by
  let a:=s.put 38 p;let b:=a.put 39 n;let c:=b.put 40 0
  have pr:p<R:=by cases t <;>obtain ⟨_,h,_⟩:=tree <;>omega
  have p1:=assign (q:=q) 38 (by decide) (vr s 44 (by decide) root pr)
  have p2:=assign (q:=q) 39 (by decide) amount
  have p3:=assign (q:=q) 40 (by decide) (lit (x:=0) b (show 0<R by omega))
  have setup:Frame q s c:=(free s 38 p (by decide)).trans ((free a 39 n (by decide)).trans (free b 40 0 (by decide)))
  have cc:c.mem 36=C:=(setup.saved low (by decide:36<64) (by decide)).trans base
  have dq:c.mem 37=q:=(setup.saved low (by decide:37<64) (by decide)).trans tmp
  have cp:c.mem 38=p:=by simp [c,b,a,NatState.put]
  have cn:c.mem 39=n:=by simp [c,b,a,NatState.put]
  have z:c.mem 40=0:=by simp [c,NatState.put]
  obtain ⟨j,d,up,exec,inp,out,_,finished,frame⟩:=sem op rev R C q p n decode name t c low cap nf cc dq cp cn z (treeFrame t tree setup) budget
  have kept:Frame q c d:=⟨inp,out,fun j free hi=>frame j (fun member=>free (Finset.mem_union.mpr (Or.inl member))) hi⟩
  have run:Checked R q (NativeContextRead.program (kind op) rev) c d (48*(height t+1)+1):=⟨j,up,exec,kept⟩
  refine ⟨d,weak (link p1 (link p2 (link p3 run))) (by omega),finished,?_⟩
  intro j no loc;apply (frame j no loc).trans
  simp [NativeContextRead.scratch] at no
  simp [c,b,a,NatState.put,Function.update_of_ne (by omega:j≠38),Function.update_of_ne (by omega:j≠39),Function.update_of_ne (by omega:j≠40)]

private theorem parent {R q} (s:NatState) (op:FragmentPass) (name:ParseSymbol→ℕ) (xs:List ParseSymbol)
    (big:1<R) (acc:accumulator R q s.mem (s.mem 40) (optionalSummary op name xs)) (budget:Budget R name xs):
    Checked R q (.ifLt 0 (reg 40) (.set 49 (cell 40 12)) (.set 49 0)) s (s.put 49 (op.apply xs).length) 2:=by
  by_cases nil:xs=[]
  · subst xs
    have ptr:s.mem 40=0:=acc
    have done:(op.apply []).length=0:=by cases op <;>rfl
    rw [done]
    exact branchNo (lit (x:=0) s (show 0<R by omega)) (vr s 40 (by decide) ptr (show 0<R by omega)) le_rfl (assign 49 (by decide) (lit (x:=0) s (show 0<R by omega)))
  · let a:=numeric op name xs
    have buf:accumulator R q s.mem (s.mem 40) (some a):=by simpa only [optionalSummary,nil,if_false] using acc
    have val:Value R s (cell 40 12) (op.apply xs).length:=record s a buf (boundEnc op name xs big budget) 2 _ rfl
    exact branchYes (lit (x:=0) s (show 0<R by omega)) (vr s 40 (by decide) rfl (show s.mem 40<R by have high:=buf.2.1;omega))
      (show 0<s.mem 40 by have high:=buf.1;omega) (assign 49 (by decide) val)

private theorem active {R C q p i} (sem:SemanticContextReadSpec) (op:FragmentPass) (rev:Bool) (name:ParseSymbol→ℕ) (decode:ℕ→ParseSymbol) (t:Bin) (s:NatState) :
    let xs:=word decode t;let reply:=nameWord name (NativeFragmentEndpoint.descriptor rev op xs i)
    128 ≤ q → q+19<R → i ≤ xs.length → s.mem 36=C → s.mem 37=q → s.mem 44=p → s.mem 45=i → s.mem 46=xs.length →
    treeAt R C q (fun a=>numeric op name (word decode a)) s.mem p t → Budget R name xs →
    ∃d,Checked R q (NativeFragmentEndpoint.program (kind op) rev) s d (96*(height t+1)+14) ∧
      d.mem 47=reply.1 ∧ d.mem 48=reply.2 ∧ d.mem 49=cut rev op xs i:=by
  intro xs reply ql cap range C0 q0 p0 i0 len tree budget
  let n:=count rev xs i;let picked:=collected rev xs i
  let f:=if rev then reg 45 else reg 46-reg 45
  have whole:xs.length<R:=budget.count
  have slim:n ≤ xs.length:=by cases rev <;> simp [n,count,range]
  have am:Value R (s.put 38 p) f n:=by
    have l:=vr (s.put 38 p) 46 (by decide) (show (s.put 38 p).mem 46=xs.length by simp [NatState.put,len]) whole
    have j:=vr (s.put 38 p) 45 (by decide) (show (s.put 38 p).mem 45=i by simp [NatState.put,i0]) (show i<R by omega)
    cases rev with
    | false=>exact minus l j
    | true=>exact j
  obtain ⟨u,first,got,_⟩:=call sem op (!rev) name decode t s f n ql cap (by omega) C0 q0 p0 tree budget am
  have subset:picked.Sublist xs:=by cases rev <;>simp only [picked,collected,Bool.false_eq_true,if_false,if_true] <;>first|exact List.drop_sublist ..|exact List.take_sublist ..
  have pickedBudget:=cropBudget budget subset
  change accumulator R q u.mem (u.mem 40) (optionalSummary op name (slice (!rev) xs (count rev xs i))) at got
  rw [sideSlice rev xs i range] at got
  have ed:=edgeBlock (kind op) rev (optionalSummary op name picked) u (by omega:1<R) cap got (someBudget (by omega) pickedBudget)
  obtain ⟨eq,nr,ans⟩:=afterEdge rev op name xs i range
  change action rev (kind op) (optionalSummary op name picked)=reply at eq
  dsimp only at ed;rw [eq] at ed
  let v:=Assign2 u 47 reply.1 48 reply.2
  have result47:v.mem 47=reply.1:=by simp [v,Assign2,NatState.put]
  have result48:v.mem 48=reply.2:=by simp [v,Assign2,NatState.put]
  have width48:reply.2<R:=by
    have fit:(nameWord name (NativeFragmentEndpoint.descriptor rev op xs i)).2 ≤ xs.length:=by
      cases rev with
      | false=>have h:=heldAtMost op false (xs.drop i);change (nameWord name (clipFragmentEnd op false (xs.drop i)).1).2 ≤ _;rw [amountArity];change fragmentHold op false (xs.drop i) ≤ _;rw [List.length_drop] at h;omega
      | true=>have h:=heldAtMost op true (xs.take i).reverse;change (nameWord name (clipFragmentEnd op true (xs.take i).reverse).1).2 ≤ _;rw [amountArity];change fragmentHold op true (xs.take i).reverse ≤ _;rw [List.length_reverse,List.length_take] at h;omega
    exact fit.trans_lt whole
  obtain ⟨cost1,c1,go1,su⟩:=first;obtain ⟨costE,cE,goE,uv⟩:=ed
  have sv:Frame q s v:=su.trans uv
  have saved (r:ℕ) (x:ℕ) (small:r<64) (free:r∉NativeFragmentEndpoint.scratch) (h:s.mem r=x) : v.mem r=x:=(sv.saved ql small free).trans h
  let m:=jump rev i reply.2;let arg:=if rev then reg 45-reg 48 else reg 45+reg 48
  have am2:Value R (v.put 38 p) arg m:=by
    have iv:=saved 45 i (by decide) (by decide) i0
    have a:=vr (v.put 38 p) 45 (by decide) (show (v.put 38 p).mem 45=i by simp [NatState.put,iv]) (show i<R by omega)
    have b:=vr (v.put 38 p) 48 (by decide) (show (v.put 38 p).mem 48=reply.2 by simp [NatState.put,result48]) width48
    cases rev with
    | false=>exact plus a b
    | true=>exact minus a b
  change m ≤ xs.length at nr
  obtain ⟨z,second,last,onlyCtx⟩:=call sem op false name decode t v arg m ql cap (by omega) (saved 36 C (by decide) (by decide) C0) (saved 37 q (by decide) (by decide) q0)
    (saved 44 p (by decide) (by decide) p0) (treeFrame t tree sv) budget am2
  change accumulator R q z.mem (z.mem 40) (optionalSummary op name (xs.take m)) at last
  have pc:=parent z op name (xs.take m) (by omega:1<R) last (cropBudget budget (List.take_sublist ..))
  let d:=z.put 49 (op.apply (xs.take m)).length
  obtain ⟨cost2,c2,go2,vz⟩:=second;obtain ⟨costP,cP,goP,zd⟩:=pc
  have side (j:ℕ) (no:j∉NativeContextRead.scratch) (low:j<64): z.mem j=v.mem j:=onlyCtx j no (Or.inl (by omega))
  change (op.apply (xs.take m)).length=cut rev op xs i at ans
  refine ⟨d,⟨cost1+(costE+(cost2+costP)),by omega,.seq go1 (.seq goE (.seq go2 goP)),su.trans (uv.trans (vz.trans zd))⟩,?_,?_,?_⟩
  · have a:=side 47 (by decide) (by decide);simpa [d,NatState.put,result47] using a
  · have a:=side 48 (by decide) (by decide);simpa [d,NatState.put,result48] using a
  · exact (show d.mem 49=(op.apply (xs.take m)).length by simp [d,NatState.put]).trans ans

private theorem engine (context:SemanticContextReadSpec) : NativeEndpointSpec:=by
  constructor
  · intro op rev R C q p i decode name t s xs cmd out low cap range cc tmp root pos len tree
    let zero:=block 47 0 48 0
    cases t with
    | none=>
      have n:xs.length=0:=rfl
      have empty:s.mem 46=0:=len.trans n
      have big:0<R:=by omega
      let u:=Assign2 s 47 0 48 0;let d:=u.put 49 0
      have p1:Checked R q zero s u 2:=pairChecked (lit (x:=0) s big) (lit (x:=0) _ big)
      have p2:=assign (q:=q) 49 (by decide) (lit (x:=0) u big)
      have go:=branchNo (lit (x:=0) s big) (vr s 46 (by decide) empty big) le_rfl (link p1 p2) (t:=NativeFragmentEndpoint.program (kind op) rev)
      obtain ⟨a,time,proof,frame⟩:=go
      refine ⟨a,d,by change a ≤ 96*(0+1)+20;omega,proof,?_,?_,?_,frame.inp,frame.out,frame.atCell⟩
      · change d.mem 47=(nameWord name (NativeFragmentEndpoint.descriptor rev op [] i)).1
        cases rev <;>simp [d,u,Assign2,NatState.put,NativeFragmentEndpoint.descriptor,clipFragmentEnd,nameWord]
      · change d.mem 48=(nameWord name (NativeFragmentEndpoint.descriptor rev op [] i)).2
        cases rev <;>simp [d,u,Assign2,NatState.put,NativeFragmentEndpoint.descriptor,clipFragmentEnd,nameWord]
      · change d.mem 49=cut rev op [] i
        cases rev <;>cases op <;>simp [d,u,Assign2,NatState.put,cut,lookupLeftCut,lookupRightCut,FragmentPass.apply,runLevel,parseRuns,halfLevel]
    | some t=>
      obtain ⟨tree,bd⟩:=tree
      have fit:xs.length<R:=bd.count
      have positive:0<xs.length:=nonzeroWords decode t
      obtain ⟨d,work,id,arity,cut⟩:=active context op rev name decode t s low cap range cc tmp root pos len tree bd
      have go:=branchYes (lit (x:=0) s (show 0<R by omega)) (vr s 46 (by decide) len fit) positive work (g:=.seq zero (.set 49 0))
      obtain ⟨a,ma,exec,frame⟩:=go
      exact ⟨a,d,by change a ≤ 96*(height t+1)+20;omega,exec,id,arity,cut,frame.inp,frame.out,frame.atCell⟩
  · intro mode rev
    have native:=native_retained_parse_contexts.1.2
    cases mode <;>cases rev <;>
      dsimp only [withEmpty,NativeFragmentEndpoint.program,invoke,readEdge,setEdge,block,Cmd.room,cell,pointer,Expr.need,Bool.not_false,Bool.not_true,if_true,if_false] <;>
      (repeat' first | exact native _ _ | apply And.intro) <;> decide

private theorem physical (h:NativeEndpointSpec) : LinkedEndpointSpec:=by
  intro op rev σ w C q p i decode name t s xs cmd out low bound range cc tmp root pos len tree wide P η pc c entry code start
  obtain ⟨cost,d,up,exec,x,y,z,ip,ot,keep⟩:=h.1 op rev (cap σ) C q p i decode name t s low bound range cc tmp root pos len tree
  obtain ⟨n,nt,done,state,early,charged⟩:=native_command_link cmd (h.2 (kind op) rev) σ w wide s d cost exec P η pc c entry code start
  let v:=run P η c n
  exact ⟨n,nt.trans (Nat.mul_le_mul_left _ up),done,(state.mem 47 (by left;decide)).trans x,(state.mem 48 (by left;decide)).trans y,
    (state.mem 49 (by left;decide)).trans z,state.input.trans (ip.trans start.input.symm),state.output.trans (ot.trans start.output.symm),
    fun j ext fresh side=>BitVec.eq_of_toNat_eq ((state.mem j ext).trans ((keep j fresh side).trans (start.mem j ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativeEndpointSpec ∧ LinkedEndpointSpec := by
  let natural:=engine native_retained_parse_contexts.2
  exact ⟨natural,physical natural⟩
