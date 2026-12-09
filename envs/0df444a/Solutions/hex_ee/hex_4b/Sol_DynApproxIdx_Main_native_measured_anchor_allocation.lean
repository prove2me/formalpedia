-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_anchor_allocation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:51:09.888166+00:00
-- url     : https://prove2.me/submissions/7b9e4e19-2131-4f4e-9bf5-5854745d02b5

import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.SignatureArena (emitFields SafeRead extend pointer cell)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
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
set_option linter.unnecessarySeqFocus false in
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)] <;> omega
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

private theorem preserved {R top next m m' p} (t : Tree) (g : placed R top m p t) (after : top ≤ next)
    (eq : ∀ i,128  ≤  i → i<top → m' i=m i) : placed R next m' p t := by
  induction t generalizing p with
  | leaf a=>
    obtain ⟨lo,cap,row,valid,f,l⟩:=g
    refine ⟨lo,by omega,?_,valid,f,l⟩
    intro j;have sz:=j.isLt
    rw [eq _ (by omega) (by omega)];exact row j
  | fork a b ia ib=>
    obtain ⟨lo,cap,row,valid,l,r⟩:=g
    have ll:=eq (p+4) (by omega) (by omega)
    have rr:=eq (p+5) (by omega) (by omega)
    refine ⟨lo,by omega,?_,valid,by rw [ll];exact ia l,by rw [rr];exact ib r⟩
    intro j;have sz:=j.isLt
    rw [eq _ (by omega) (by omega),ll,rr,row]

private theorem header {R top m p} (t : Tree) (g : placed R top m p t) :
    128 ≤ p ∧ p+9 ≤ top ∧ (∀ j : Fin 9,m (p+j)=(fields (m (p+4)) (m (p+5)) t)[j.val]!) ∧ ∀ a,weight a t<R := by
  cases t <;> exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1⟩

private theorem cache {R top m p} (t : Tree) (g : placed R top m p t) (axis : Axis) :
    m (p+5+axis.field)=weight axis t := by
  have row:=(header t g).2.2.1
  cases t <;> cases axis <;> first | exact row 6 | exact row 7 | exact row 8

private theorem can_read {R top m p} (t : Tree) (g : placed R top m p t) (space : top ≤ R) : stored R m p t := by
  induction t generalizing p with
  | leaf a=>
    have all:=cache (.leaf a) g
    obtain ⟨lo,bound,row,weights,small,small'⟩:=g
    refine ⟨⟨lo,by omega,fun axis=>⟨all axis,weights axis⟩⟩,row 0,row 4,row 5,small,small'⟩
  | fork a b ia ib=>
    have all:=cache (.fork a b) g
    obtain ⟨lo,bound,row,weights,left,right⟩:=g
    refine ⟨⟨lo,by omega,fun axis=>⟨all axis,weights axis⟩⟩,row 0,?_,ia left,ib right⟩
    intro axis;cases axis <;> first | exact row 1 | exact row 2 | exact row 3

private theorem commit (R top : ℕ) (s : NatState) (exprs : List Expr) (row : List ℕ)
    (dst : s.mem 6=top) (big : 128 ≤ top) (space : top+9<R) (n : exprs.length=9)
    (valid : ∀ e∈exprs,SafeRead top s.mem e ∧ e.small R s.mem)
    (keys : exprs.map (Expr.eval s.mem)=row) :
    ∃ t,BEval R (emitFields 6 0 exprs) s 9 t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ j : Fin 9,t.mem (top+j)=row[j.val]!) ∧ ∀ i,i<top ∨ top+9  ≤  i → t.mem i=s.mem i := by
  obtain ⟨d,work,input,output,write⟩:=emit_run R top 6 0 exprs s (by decide) dst big (by simp [n];omega) valid
  have count : row.length=9 := by rw [←keys,List.length_map,n]
  rw [n] at work;simp only [Nat.add_zero,keys] at write
  refine ⟨d,work,input,output,?_,?_⟩
  · intro j;have hp : j.val<row.length := by rw [count];exact j.isLt
    simp [write,extend,hp]
  · intro i hi;rw [write];rcases hi with lo|hi
    · simp [extend,show ¬ top  ≤  i by omega]
    · simp [extend,show top  ≤  i by omega,List.getElem?_eq_none (by omega : row.length ≤ i-top)]

private theorem valid_reg (R top : ℕ) (s : NatState) (i : ℕ) (small : i<64) (big : 128 ≤ top) (value : s.mem i<R) :
    SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem := ⟨by change i<top;omega,by exact ⟨Or.inl small,value⟩⟩
private theorem valid_cell (R top : ℕ) (s : NatState) (r p col val : ℕ) (small : r<64) (dst : s.mem r=p)
    (beginAt : 128 ≤ p) (bound : p+col<top) (cap : top<R) (value : s.mem (p+col)=val) (fit : val<R) :
    (SafeRead top s.mem (cell r col) ∧ (cell r col).small R s.mem) ∧ (cell r col).eval s.mem=val := by
  simp [SafeRead,cell,pointer,Expr.small,Expr.eval,Op.nat,Outside,dst,value];omega

private theorem leaf_alloc (R top : ℕ) (s : NatState) (x : Payload) (big : 128 ≤ top) (space : top+9<R)
    (dst : s.mem 6=top) (raw : s.mem 7=x.letters) (live : s.mem 8=x.live) (fst : s.mem 9=x.first) (snd : s.mem 10=x.second)
    (r : x.letters<R) (a : x.live<R) (b : x.first<R) (c : x.second<R) : Built R top leafCmd s (.leaf x) := by
  have good (e : Expr) (mem : e∈leafFields) : SafeRead top s.mem e ∧ e.small R s.mem := by
    simp only [leafFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | apply valid_reg _ _ _ _ (by decide) big (by omega) | exact ⟨trivial,by change 0<R;omega⟩ | exact ⟨trivial,by change 1<R;omega⟩
  have keys : leafFields.map (Expr.eval s.mem)=fields 0 0 (.leaf x) := by simp [leafFields,fields,Expr.eval,raw,live,fst,snd]
  obtain ⟨out,work,input,output,rows,frame⟩:=commit R top s leafFields (fields 0 0 (.leaf x)) dst big space rfl good keys
  refine ⟨out,work,input,output,⟨big,by omega,?_,?_,b,c⟩,frame⟩
  · exact rows
  · intro axis;cases axis <;> simp [weight] <;> omega

private theorem fork_alloc (R top : ℕ) (s : NatState) (a b : Tree) (l r : ℕ) (space : top+9<R)
    (dst : s.mem 6=top) (left : s.mem 7=l) (right : s.mem 8=r)
    (lc : placed R top s.mem l a) (rc : placed R top s.mem r b) (fits : ∀ x,weight x a+weight x b<R) : Built R top forkCmd s (.fork a b) := by
  have la:=header a lc
  have rb:=header b rc
  have dim (x : Axis) : x.field ≤ 3 := by cases x <;> decide
  have readLeft (x : Axis) :=valid_cell R top s 7 l (5+x.field) (weight x a) (by decide) left la.1
    (by have d:=dim x;omega) (by omega) (by simpa only [Nat.add_assoc] using cache a lc x) (la.2.2.2 x)
  have readRight (x : Axis) :=valid_cell R top s 8 r (5+x.field) (weight x b) (by decide) right rb.1
    (by have d:=dim x;omega) (by omega) (by simpa only [Nat.add_assoc] using cache b rc x) (rb.2.2.2 x)
  have plus (x : Axis) : SafeRead top s.mem (cell 7 (5+x.field)+cell 8 (5+x.field)) ∧ (cell 7 (5+x.field)+cell 8 (5+x.field)).small R s.mem :=
    ⟨⟨(readLeft x).1.1,(readRight x).1.1⟩,(readLeft x).1.2,(readRight x).1.2⟩
  have good (e : Expr) (mem : e∈forkFields) : SafeRead top s.mem e ∧ e.small R s.mem := by
    simp only [forkFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | exact ⟨trivial,by change 1<R;omega⟩ | exact (readLeft .rows).1 | exact (readLeft .letters).1 | exact (readLeft .live).1 | apply valid_reg _ _ _ _ (by decide) (by omega) (by omega) | exact plus .rows | exact plus .letters | exact plus .live
  have keys : forkFields.map (Expr.eval s.mem)=fields l r (.fork a b) := by
    have rr:= (readLeft .rows).2;have rl:=(readLeft .letters).2;have ra:=(readLeft .live).2
    have br:=(readRight .rows).2;have bl:=(readRight .letters).2;have ba:=(readRight .live).2
    change (cell 7 6).eval s.mem=_ at rr
    change (cell 7 7).eval s.mem=_ at rl
    change (cell 7 8).eval s.mem=_ at ra
    change (cell 8 6).eval s.mem=_ at br
    change (cell 8 7).eval s.mem=_ at bl
    change (cell 8 8).eval s.mem=_ at ba
    simp only [forkFields,List.map_cons,List.map_nil,fields,show ∀ x y : Expr,(x+y).eval s.mem=x.eval s.mem+y.eval s.mem from fun _ _=>rfl,rr,rl,ra,br,bl,ba]
    simp [Expr.eval,left,right]
  obtain ⟨out,work,input,output,rows,frame⟩:=commit R top s forkFields (fields l r (.fork a b)) dst (by omega) space rfl good keys
  have pLeft : out.mem (top+4)=l := rows 4
  have pRight : out.mem (top+5)=r := rows 5
  refine ⟨out,work,input,output,⟨by omega,by omega,?_,fits,?_,?_⟩,frame⟩
  · rw [pLeft,pRight];exact rows
  · rw [pLeft];exact preserved a lc (by omega) (fun i _ hi=>frame i (Or.inl hi))
  · rw [pRight];exact preserved b rc (by omega) (fun i _ hi=>frame i (Or.inl hi))

theorem solution (R top : ℕ) (s : NatState) :
    (∀ (t : Tree) (p : ℕ),placed R top s.mem p t → top ≤ R → stored R s.mem p t) ∧
    (∀ (t : Tree) (p next : ℕ) (m : ℕ→ℕ),placed R top s.mem p t → top ≤ next →
      (∀ i,128 ≤ i → i<top → m i=s.mem i) → placed R next m p t) ∧
    (∀ (x : Payload),128 ≤ top → top+9<R → s.mem 6=top → s.mem 7=x.letters → s.mem 8=x.live →
      s.mem 9=x.first → s.mem 10=x.second → x.letters<R → x.live<R → x.first<R → x.second<R → Built R top leafCmd s (.leaf x)) ∧
    (∀ (a b : Tree) (l r : ℕ),top+9<R → s.mem 6=top → s.mem 7=l → s.mem 8=r →
      placed R top s.mem l a → placed R top s.mem r b → (∀ axis,weight axis a+weight axis b<R) → Built R top forkCmd s (.fork a b)) ∧
    leafCmd.room ∧ forkCmd.room := by
  refine ⟨fun _ _ g cap=>can_read _ g cap,fun _ _ _ _ g later matchAt=>preserved _ g later matchAt,
    leaf_alloc R top s,fork_alloc R top s,?_,?_⟩
  · unfold leafCmd leafFields;dsimp [emitFields,Cmd.room,pointer,Expr.need];decide
  · unfold forkCmd forkFields;dsimp [emitFields,Cmd.room,pointer,cell,Expr.need];decide
