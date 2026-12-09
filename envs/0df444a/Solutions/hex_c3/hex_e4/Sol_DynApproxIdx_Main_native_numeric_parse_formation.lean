-- Prove2me | solution 1 for DynApproxIdx.Main.native_numeric_parse_formation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:58:33.027003+00:00
-- url     : https://prove2.me/submissions/52417ef3-55b5-4a32-906e-71459feb86d4

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

open DynApproxIdx.Main NumericParsePass NativeNumericFormation RangeTree.RAM SignatureArena
open RangeTree.RAM.Expr (reg)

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

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem sourceLen (width : ℕ → ℕ) (side : ℕ → Bool) (xs : List ℕ) : (source width side xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (triple width side x++source width side xs).length=3*(xs.length+1);rw [List.length_append,ih];change 3+_= _;omega

private def Draw (R : ℕ) (cmd : Cmd) (s : NatState) (p : ℕ) (data : List ℕ) :=
  ∃ (cost : ℕ) (d : NatState),cost≤7 ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
    d.mem 59=p ∧ wordsAt d.mem p data ∧ ∀j,j≠59 → (j<p ∨ p+6≤j) → d.mem j=s.mem j

private theorem fromFields (R q : ℕ) (es : List Expr) (s : NatState) (dq : s.mem 59=q) (lo : 128 ≤ q) (cap : q+6<R)
    (len : es.length=6) (valid : ∀e∈es, SafeRead q s.mem e ∧ e.small R s.mem) :
    Draw R (emitFields 59 0 es) s q (es.map (Expr.eval s.mem)) := by
  obtain ⟨d,tr,di,do',df⟩:=emit_run R q 59 0 es s (by decide) dq lo (by omega) valid
  have frame (j : ℕ) (rg : j<q ∨ q+6≤j) : d.mem j=s.mem j := by
    rw [df,Nat.add_zero]
    rcases rg with low|high
    · simp [extend,show ¬ q≤j by omega]
    · simp [extend,show q≤j by omega,List.getElem?_eq_none (by simpa [len] using (show 6≤j-q by omega) : (es.map (Expr.eval s.mem)).length≤j-q)]
  refine ⟨_,d,by omega,tr,di,do',(frame 59 (Or.inl (by omega))).trans dq,?_,fun j _ => frame j⟩
  intro i hi
  rw [df,Nat.add_zero,extend,if_pos (by omega),show q+i-q=i by omega,List.getElem?_eq_getElem hi,getElem!_pos (es.map (Expr.eval s.mem)) i hi];rfl

private theorem reserveFields (R q : ℕ) (es : List Expr) (s : NatState) (dq : s.mem 59=q+6) (lo : 128 ≤ q) (cap : q+6<R)
    (len : es.length=6)
    (pres : ∀e∈es,e.eval (s.put 59 q).mem=e.eval s.mem ∧ SafeRead q (s.put 59 q).mem e ∧ e.small R (s.put 59 q).mem) :
    Draw R (prepend es) s q (es.map (Expr.eval s.mem)) := by
  let v:=s.put 59 q
  have start : BEval R (.set 59 (reg 59-6)) s 1 v := by
    change BEval _ _ _ _ (s.put 59 q);rw [show q=s.mem 59-6 by omega];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 6<R;omega⟩
  obtain ⟨d,act,di,do',df⟩:=emit_run R q 59 0 es v (by decide) (by simp [v,NatState.put]) lo (by omega) (fun e he => (pres e he).2)
  have vals : es.map (Expr.eval v.mem)=es.map (Expr.eval s.mem) := List.map_congr_left (fun e he => (pres e he).1)
  have frame (j : ℕ) (rg : j<q ∨ q+6≤j) : d.mem j=v.mem j := by
    rw [df,Nat.add_zero]
    rcases rg with low|high
    · simp [extend,show ¬ q≤j by omega]
    · simp [extend,show q≤j by omega,List.getElem?_eq_none (by simpa [len] using (show 6≤j-q by omega) : (es.map (Expr.eval v.mem)).length≤j-q)]
  refine ⟨_,d,by omega,.seq start act,di,do',(frame 59 (Or.inl (by omega))).trans (by simp [v,NatState.put]),?_,?_⟩
  · intro i hi;rw [df,Nat.add_zero,vals,extend,if_pos (by omega),show q+i-q=i by omega,List.getElem?_eq_getElem hi,getElem!_pos (es.map (Expr.eval s.mem)) i hi];rfl
  · intro j ne rg;exact (frame j rg).trans (by simp [v,NatState.put,Function.update_of_ne ne])
private theorem regVal {s : NatState} {R r} (small : r<64) (v : s.mem r<R) : (reg r).small R s.mem := ⟨Or.inl small,v⟩
private theorem cellVal {s : NatState} {R r p} (i : ℕ) (small : r<64) (ptr : s.mem r=p) (big : 128 ≤ p) (ad : p+i<R)
    (v : s.mem (p+i)<R) : (cell r i).small R s.mem := by
  refine ⟨⟨regVal small (by omega),by change i<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+i;omega
  · change s.mem (s.mem r+i)<R;rwa [ptr]
private theorem cellRead {s : NatState} {R r p q} (i : ℕ) (small : r<64) (ptr : s.mem r=p) (big : 128 ≤ p) (ad : p+i<q) (cap : q<R)
    (v : s.mem (p+i)<R) : SafeRead q s.mem (cell r i) ∧ (cell r i).small R s.mem := by
  refine ⟨⟨⟨by change r<q;omega,trivial⟩,by change s.mem r+i<q;omega⟩,cellVal i small ptr big (by omega) v⟩
private theorem literalRead {q R} (n : ℕ) (v : n<R) (s : NatState) : SafeRead q s.mem (.lit n) ∧ (Expr.lit n).small R s.mem := ⟨trivial,v⟩

private theorem drawOne (power : Bool) {R p q x w} (s : NatState) (rd : s.mem 57=p) (dest : s.mem 59=q+6)
    (big : 128 ≤ p) (sep : p+3≤q) (cap : q+6<R) (rx : s.mem p=x) (rw' : s.mem (p+1)=w) (bx : x<R) (bw : w<R) :
    Draw R (prepend (if power then runFields else keepFields)) s q [if power then 1 else 3,x,if power then 1 else 0,w,w,0] := by
  let v:=s.put 59 q
  have v57 : v.mem 57=p := by simp [v,NatState.put,rd]
  have v0 : v.mem (p+0)=s.mem (p+0) := by simp [v,NatState.put,Function.update_of_ne (by omega : p≠59)]
  have v1 : v.mem (p+1)=s.mem (p+1) := by simp [v,NatState.put,Function.update_of_ne (by omega : p+1≠59)]
  have expr (i : ℕ) (sm : i≤1) (same : v.mem (p+i)=s.mem (p+i)) (small : s.mem (p+i)<R) :
      (cell 57 i).eval v.mem=(cell 57 i).eval s.mem ∧ SafeRead q v.mem (cell 57 i) ∧ (cell 57 i).small R v.mem := by
    refine ⟨?_,cellRead i (by decide) v57 big (by omega) (by omega) (same.trans_lt small)⟩
    change v.mem (v.mem 57+i)=s.mem (s.mem 57+i);rwa [v57,rd]
  have a:=expr 0 (by decide) v0 (by simpa only [Nat.add_zero,rx] using bx)
  have b:=expr 1 (by decide) v1 (by rwa [rw'])
  have lit (n : ℕ) (nh : n≤3) : (Expr.lit n).eval v.mem=(Expr.lit n).eval s.mem ∧ SafeRead q v.mem (.lit n) ∧ (Expr.lit n).small R v.mem :=
    ⟨rfl,literalRead n (by omega) v⟩
  cases power
  case false =>
    change Draw R (prepend keepFields) s q [3,x,0,w,w,0]
    convert reserveFields R q keepFields s dest (by omega) cap rfl ?_ using 1
    · simp [keepFields,cell,pointer,Expr.eval,Op.nat,rd,rx,rw']
    · intro e mem
      simp only [keepFields,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact a | exact b | exact lit _ (by decide)
  case true =>
    change Draw R (prepend runFields) s q [1,x,1,w,w,0]
    convert reserveFields R q runFields s dest (by omega) cap rfl ?_ using 1
    · simp [runFields,cell,pointer,Expr.eval,Op.nat,rd,rx,rw']
    · intro e mem
      simp only [runFields,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact a | exact b | exact lit _ (by decide)

private theorem drawPair {R p q x y w z} (s : NatState) (rd : s.mem 57=p) (dest : s.mem 59=q)
    (big : 128 ≤ p) (sep : p+6≤q) (cap : q+6<R) (rx : s.mem p=x) (rw' : s.mem (p+1)=w)
    (ry : s.mem (p+3)=y) (rz : s.mem (p+4)=z) (bx : x<R) (bw : w<R) (by' : y<R) (bz : z<R) :
    Draw R (emitFields 59 0 pairFields) s q [2,x,y,w,w+z,0] := by
  have a:=cellRead (s:=s) (p:=p) (q:=q) 0 (by decide : 57<64) rd big (by omega) (by omega : q<R) (by simpa only [Nat.add_zero,rx] using bx)
  have b:=cellRead (s:=s) (q:=q) 1 (by decide : 57<64) rd big (by omega) (by omega : q<R) (by rwa [rw'])
  have c:=cellRead (s:=s) (q:=q) 3 (by decide : 57<64) rd big (by omega) (by omega : q<R) (by rwa [ry])
  have d:=cellRead (s:=s) (q:=q) 4 (by decide : 57<64) rd big (by omega) (by omega : q<R) (by rwa [rz])
  convert fromFields R q pairFields s dest (by omega) cap rfl ?_ using 1
  · simp [pairFields,cell,pointer,Expr.eval,Op.nat,rd,rx,rw',ry,rz]
  · intro e mem
    simp only [pairFields,List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact literalRead _ (by change 2<R;omega) s
    · exact a
    · exact c
    · exact b
    · exact ⟨⟨b.1,d.1⟩,b.2,d.2⟩
    · exact literalRead _ (by change 0<R;omega) s

private theorem drawGrow {R p q x n w} (s : NatState) (rd : s.mem 57=p) (dest : s.mem 59=q)
    (big : 128 ≤ p) (sep : p+3≤q) (cap : q+6<R) (rw' : s.mem (p+1)=w) (old : wordsAt s.mem q [1,x,n,w,n*w,0]) (bw : w<R) (bn : n<R) (bnw : n*w<R) :
    Draw R growRun s q [1,x,n+1,w,(n+1)*w,0] := by
  let v:=s.put (q+2) (n+1)
  let d:=v.put (q+4) ((n+1)*w)
  have f {i : ℕ} (h : i≠q+2) : v.mem i=s.mem i := by simp [v,NatState.put,Function.update_of_ne h]
  have g {i : ℕ} (h : i≠q+4) : d.mem i=v.mem i := by simp [d,NatState.put,Function.update_of_ne h]
  have v59 := (f (by omega : 59≠q+2)).trans dest
  have v57 := (f (by omega : 57≠q+2)).trans rd
  have n2 : s.mem (q+2)=n := old 2 (by simp)
  have n4 : s.mem (q+4)=n*w := old 4 (by simp)
  have v4 := (f (by omega : q+4≠q+2)).trans n4
  have v1 := (f (by omega : p+1≠q+2)).trans rw'
  have read2 := cellVal (s:=s) (p:=q) (R:=R) 2 (by decide : 59<64) dest (by omega) (by omega) (n2.trans_lt bn)
  have read4 := cellVal (s:=v) (p:=q) (R:=R) 4 (by decide : 59<64) v59 (by omega) (by omega) (v4.trans_lt bnw)
  have read1 := cellVal (s:=v) (p:=p) (R:=R) 1 (by decide : 57<64) v57 big (by omega) (v1.trans_lt bw)
  have first : BEval R (.store (pointer 59 2) (cell 59 2+1)) s 1 v := by
    change BEval _ _ _ _ (s.put (q+2) (n+1))
    have stored : BEval R (.store (pointer 59 2) (cell 59 2+1)) s 1 _ :=
      .store ⟨regVal (by decide) (by omega),by change 2<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 59+2;omega)) ⟨read2,by change 1<R;omega⟩
    simpa [pointer,cell,Expr.eval,Op.nat,dest,n2] using stored
  have second : BEval R (.store (pointer 59 4) (cell 59 4+cell 57 1)) v 1 d := by
    have stored : BEval R (.store (pointer 59 4) (cell 59 4+cell 57 1)) v 1 _ :=
      .store ⟨regVal (by decide) (by omega),by change 4<R;omega⟩ (Or.inr (by change 128 ≤ v.mem 59+4;omega)) ⟨read4,read1⟩
    simpa [d,pointer,cell,Expr.eval,Op.nat,v59,v57,v4,v1,Nat.add_mul] using stored
  refine ⟨_,d,by decide,.seq first second,rfl,rfl,(g (by omega)).trans v59,?_,?_⟩
  · intro i hi;change i<6 at hi;interval_cases i
    · exact (g (by omega)).trans ((f (by omega)).trans (old 0 (by simp)))
    · exact (g (by omega)).trans ((f (by omega)).trans (old 1 (by simp)))
    · exact (g (by omega)).trans (by simp [v,NatState.put])
    · exact (g (by omega)).trans ((f (by omega)).trans (old 3 (by simp)))
    · simp [d,NatState.put]
    · exact (g (by omega)).trans ((f (by omega)).trans (old 5 (by simp)))
  · intro j _ disj;exact (g (by omega)).trans (f (by omega))
private def Stage (R limit : ℕ) (cmd : Cmd) (s : NatState) (last : ℕ) (width : ℕ → ℕ) (out : List Item) :=
  ∃ (cost : ℕ) (d : NatState),cost≤limit ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
    d.mem 59+6*out.length=last ∧ wordsAt d.mem (d.mem 59) (records width out) ∧
    ∀j,j≠59 → (j<d.mem 59 ∨ last≤j) → d.mem j=s.mem j

private theorem combine {R q last} {cmd : Cmd} {s : NatState} {width : ℕ → ℕ} (a : Item) (tail : List Item)
    (action : Draw R cmd s q (descriptor width a)) (hi : 128 ≤ q) (size : q+6+6*tail.length=last)
    (rest : wordsAt s.mem (q+6) (records width tail)) : Stage R 7 cmd s last width (a::tail) := by
  obtain ⟨n,d,nt,run,di,do',dq,first,frame⟩:=action
  refine ⟨n,d,nt,run,di,do',by rw [dq,List.length_cons];omega,?_,?_⟩
  · rw [dq];change wordsAt _ _ (descriptor width a++records width tail)
    apply arrCat.mpr
    rw [recLen];exact ⟨first,arrChange rest (fun j lo _ => frame j (by omega) (Or.inr lo))⟩
  · intro j ne range;rw [dq] at range;exact frame j ne (by omega)

private theorem widen {R n n' cmd s last width out} (h : Stage R n cmd s last width out) (upper : n≤n') : Stage R n' cmd s last width out := by
  obtain ⟨k,d,le,rest⟩:=h;exact ⟨k,d,le.trans upper,rest⟩

private theorem yes {R n cmd other s last width out} (a b : Expr) (ha : a.small R s.mem) (hb : b.small R s.mem)
    (test : a.eval s.mem<b.eval s.mem) (h : Stage R n cmd s last width out) : Stage R (n+1) (.ifLt a b cmd other) s last width out := by
  obtain ⟨k,d,le,act,rest⟩:=h;exact ⟨_,d,by omega,Executes.yes ⟨ha,hb⟩ test act,rest⟩
private theorem no {R n cmd other s last width out} (a b : Expr) (ha : a.small R s.mem) (hb : b.small R s.mem)
    (test : b.eval s.mem≤a.eval s.mem) (h : Stage R n cmd s last width out) : Stage R (n+1) (.ifLt a b other cmd) s last width out := by
  obtain ⟨k,d,le,act,rest⟩:=h;exact ⟨_,d,by omega,Executes.no ⟨ha,hb⟩ test act,rest⟩

private theorem rowSums (width : ℕ → ℕ) (xs : List ℕ) :
    ((rows xs).map Prod.snd).sum=xs.length ∧ ((rows xs).map (fun r => r.2*width r.1)).sum=mass width xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases prev : rows xs with
    | nil =>
      simp only [prev,List.map_nil,List.sum_nil] at ih
      simp only [rows,prev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,mass] at *
      omega
    | cons h tail =>
      obtain ⟨y,n⟩:=h
      simp only [prev,List.map_cons,List.sum_cons] at ih
      change n+_=xs.length ∧ n*width y+_=mass width xs at ih
      change _=_ ∧ _=width x+mass width xs
      by_cases eq : x=y
      · subst y;simp only [rows,prev,ite_true,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,List.length_cons];omega
      · simp only [rows,prev,if_neg eq,List.map_cons,List.sum_cons,Nat.one_mul,List.length_cons];omega

private theorem firstRowID {xs : List ℕ} {y n tail} (eq : rows xs=(y,n)::tail) : y∈xs := by
  cases xs with
  | nil => simp [rows] at eq
  | cons x rest =>
    cases seen : rows rest with
    | nil => simp only [rows,seen,List.cons.injEq,Prod.mk.injEq] at eq;simp [eq.1.1]
    | cons h more =>
      obtain ⟨z,k⟩:=h
      by_cases hz : x=z
      · simp only [rows,seen,if_pos hz,List.cons.injEq,Prod.mk.injEq] at eq;simp [eq.1.1]
      · simp only [rows,seen,if_neg hz,List.cons.injEq,Prod.mk.injEq] at eq;simp [eq.1.1]

private theorem halfKeep (side : ℕ → Bool) {x : ℕ} (xs : List ℕ) (h : side x=false) :
    halfItems side (x::xs)=Item.keep x::halfItems side xs := by
  cases xs with | nil => rfl | cons y ys => simp [halfItems,h]
private theorem nonemptyHalf (side : ℕ → Bool) (x : ℕ) (xs : List ℕ) : 0<(halfItems side (x::xs)).length := by
  cases xs with
  | nil => change 0<1;decide
  | cons y ys => rw [halfItems];split <;> simp
private theorem beginRow (mode : Bool) {R p q last x} {width : ℕ → ℕ} (prev : List Item) (s : NatState)
    (rd : s.mem 57=p) (dest : s.mem 59=q) (big : 128 ≤ p) (sep : p+3+6≤q) (cap : last<R)
    (size : q+6*prev.length=last) (rx : s.mem p=x) (rw' : s.mem (p+1)=width x) (bx : x<R) (bw : width x<R)
    (old : wordsAt s.mem q (records width prev)) :
    Stage R 7 (prepend (if mode then runFields else keepFields)) s last width ((if mode then Item.make (.power x 1) else .keep x)::prev) := by
  have location : q-6+6=q := by omega
  have work := drawOne mode s rd (dest.trans location.symm) big (by omega) (by omega : q-6+6<R) rx rw' bx bw
  apply combine _ prev (q:=q-6) _ (by omega) (by omega) (by rwa [location])
  cases mode <;> simpa [descriptor] using work

private theorem runRow {R p q last x} (xs : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (s : NatState)
    (rd : s.mem 57=p) (dest : s.mem 59=q) (end' : s.mem 60=last) (big : 128 ≤ p)
    (sep : p+3+3*xs.length+6≤q) (cap : last<R) (small : ∀z∈x::xs,z<R) (raw : mass width (x::xs)<R)
    (input : wordsAt s.mem p (source width side (x::xs))) (size : q+6*(runItems xs).length=last) (old : wordsAt s.mem q (records width (runItems xs))) :
    Stage R 10 runStep s last width (runItems (x::xs)) := by
  have ⟨header,_⟩:=arrCat.mp (show wordsAt s.mem p (triple width side x++source width side xs) from input)
  have x0 : s.mem p=x := by simpa [triple] using header 0 (by simp [triple])
  have x1 : s.mem (p+1)=width x := header 1 (by simp [triple])
  have bx := small x (by simp)
  change width x+mass width xs<R at raw
  have fst := beginRow true (runItems xs) s rd dest big (by omega) cap size x0 x1 bx (by omega) old
  have q59 := regVal (s:=s) (R:=R) (by decide : 59<64) (by omega)
  have q60 := regVal (s:=s) (R:=R) (by decide : 60<64) (by omega)
  cases eq : rows xs with
  | nil =>
    have h : q=last := by simpa [runItems,eq] using size
    have form : runItems (x::xs)=Item.make (.power x 1)::runItems xs := by simp [runItems,rows,eq]
    rw [form]
    exact widen (no (reg 59) (reg 60) q59 q60 (by change s.mem 60 ≤ s.mem 59;omega) fst) (by decide)
  | cons row rest =>
    obtain ⟨y,n⟩:=row
    let tail := rest.map fun z => Item.make (.power z.1 z.2)
    have oldForm : runItems xs=Item.make (.power y n)::tail := by simp [runItems,eq,tail]
    have oldAt : wordsAt s.mem q (descriptor width (.make (.power y n))++records width tail) := by rwa [oldForm] at old
    have ⟨head,remain⟩:=arrCat.mp oldAt
    rw [recLen] at remain
    have hi : q+6+6*tail.length=last := by rw [oldForm,List.length_cons] at size;omega
    have by' := small y (List.mem_cons_of_mem _ (firstRowID eq))
    have y1 : s.mem (q+1)=y := head 1 (by simp [descriptor])
    have src := cellVal (s:=s) (p:=p) (R:=R) 0 (by decide : 57<64) rd big (by omega) (by simpa only [Nat.add_zero,x0] using bx)
    have dst := cellVal (s:=s) (p:=q) (R:=R) 1 (by decide : 59<64) dest (by omega) (by omega) (y1.trans_lt by')
    have xv : (cell 57 0).eval s.mem=x := by simpa [cell,pointer,Expr.eval,Op.nat,rd] using x0
    have yv : (cell 59 1).eval s.mem=y := by simpa [cell,pointer,Expr.eval,Op.nat,dest] using y1
    have test : (reg 59).eval s.mem<(reg 60).eval s.mem := by change s.mem 59<s.mem 60;omega
    by_cases xy : x=y
    · rw [←xy] at eq head yv y1
      have ⟨a,b⟩:=rowSums width xs
      rw [eq] at a b
      simp only [List.map_cons,List.sum_cons] at a b
      have repaired:=drawGrow (x:=x) (n:=n) s rd dest big (by omega) (by omega : q+6<R) x1 head (by omega) (by omega) (by omega)
      have join := combine (.make (.power x (n+1))) tail repaired (by omega) hi remain
      have form : runItems (x::xs)=Item.make (.power x (n+1))::tail := by simp [runItems,rows,eq,tail]
      rw [form];exact yes _ _ q59 q60 test (no _ _ src dst (by omega) (no _ _ dst src (by omega) join))
    · have form : runItems (x::xs)=Item.make (.power x 1)::runItems xs := by simp [runItems,rows,eq,xy]
      rw [form]
      by_cases less : x<y
      · exact widen (yes _ _ q59 q60 test (yes _ _ src dst (by omega) fst)) (by decide)
      · exact yes _ _ q59 q60 test (no _ _ src dst (by omega) (yes _ _ dst src (by omega) fst))
private theorem pairRow {R p q last x} (xs : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (s : NatState)
    (rd : s.mem 57=p) (dest : s.mem 59=q) (end' : s.mem 60=last) (big : 128 ≤ p)
    (sep : p+3+3*xs.length+6≤q) (cap : last<R) (small : ∀z∈x::xs,z<R) (raw : mass width (x::xs)<R)
    (input : wordsAt s.mem p (source width side (x::xs))) (size : q+6*(halfItems side xs).length=last) (old : wordsAt s.mem q (records width (halfItems side xs))) :
    Stage R 10 pairStep s last width (halfItems side (x::xs)) := by
  obtain ⟨header,suffix⟩:=arrCat.mp (show wordsAt s.mem p (triple width side x++source width side xs) from input)
  change wordsAt s.mem (p+3) _ at suffix
  have x0 : s.mem p=x := by simpa [triple] using header 0 (by simp [triple])
  have x1 : s.mem (p+1)=width x := header 1 (by simp [triple])
  have x2 : s.mem (p+2)=(if side x then 1 else 0) := header 2 (by simp [triple])
  have bx := small x (by simp)
  change width x+mass width xs<R at raw
  have fst := beginRow false (halfItems side xs) s rd dest big (by omega) cap size x0 x1 bx (by omega) old
  have q59 := regVal (s:=s) (R:=R) (by decide : 59<64) (by omega)
  have q60 := regVal (s:=s) (R:=R) (by decide : 60<64) (by omega)
  have zero : (0 : Expr).small R s.mem := by change 0<R;omega
  have sideX := cellVal (s:=s) (p:=p) (R:=R) 2 (by decide : 57<64) rd big (by omega) (by rw [x2];split <;> omega)
  have xsym : (cell 57 2).eval s.mem=if side x then 1 else 0 := by simpa only [cell,pointer,Expr.eval,Op.nat,rd] using x2
  cases sx : side x with
  | false =>
    rw [halfKeep side xs sx];simp [sx] at xsym
    exact widen (no 0 _ zero sideX (by change (cell 57 2).eval s.mem≤0;omega) fst) (by decide)
  | true =>
    simp [sx] at xsym
    have test : (0 : Expr).eval s.mem<(cell 57 2).eval s.mem := by change 0<(cell 57 2).eval s.mem;omega
    cases xs with
    | nil =>
      have qeq : q=last := by simpa [halfItems] using size
      exact widen (yes 0 _ zero sideX test (no _ _ q59 q60 (by change s.mem 60 ≤ s.mem 59;omega) fst)) (by decide)
    | cons y ys =>
      have npos := nonemptyHalf side y ys
      have qlt : (reg 59).eval s.mem<(reg 60).eval s.mem := by change s.mem 59<s.mem 60;omega
      obtain ⟨next,_⟩:=arrCat.mp (show wordsAt s.mem (p+3) (triple width side y++source width side ys) from suffix)
      have y0 : s.mem (p+3)=y := by simpa [triple] using next 0 (by simp [triple])
      have y1 : s.mem (p+4)=width y := next 1 (by simp [triple])
      have y2 : s.mem (p+5)=(if side y then 1 else 0) := next 2 (by simp [triple])
      have sideY := cellVal (s:=s) (p:=p) (R:=R) 5 (by decide : 57<64) rd big (by simp only [List.length_cons] at sep;omega) (by rw [y2];split <;> omega)
      have ysym : (cell 57 5).eval s.mem=if side y then 1 else 0 := by simpa only [cell,pointer,Expr.eval,Op.nat,rd] using y2
      cases sy : side y with
      | true =>
        have form : halfItems side (x::y::ys)=Item.keep x::halfItems side (y::ys) := by rw [halfItems];simp [sx,sy]
        rw [form];exact yes _ _ zero sideX test (yes _ _ q59 q60 qlt (yes _ _ zero sideY (by change 0<_;simp [sy] at ysym;omega) fst))
      | false =>
        have eq := halfKeep side ys sy
        have form : halfItems side (x::y::ys)=Item.make (.pair x y)::halfItems side ys := by rw [halfItems];simp [sx,sy]
        rw [eq,List.length_cons] at size
        rw [eq] at old
        have ⟨_,tail⟩:=arrCat.mp (show wordsAt s.mem q (descriptor width (.keep y)++records width (halfItems side ys)) from old)
        rw [recLen] at tail
        change width x+(width y+mass width ys)<R at raw
        have emit := drawPair s rd dest big (by simp only [List.length_cons] at sep;omega) (by omega : q+6<R) x0 x1 y0 y1 bx (by omega)
          (small y (by simp)) (by omega)
        have paired:=combine (last:=last) (.make (.pair x y)) _ emit (by omega) (by omega) tail
        rw [form];exact yes _ _ zero sideX test (yes _ _ q59 q60 qlt (no _ _ zero sideY (by change _≤0;simp [sy] at ysym;omega) paired))
private theorem diffLen (mode : Pass) (side : ℕ → Bool) (x : ℕ) (xs : List ℕ) : (items mode side xs).length≤(items mode side (x::xs)).length ∧
    (items mode side (x::xs)).length≤(items mode side xs).length+1 := by
  cases mode with
  | runs =>
    simp only [items,runItems,List.length_map]
    cases prev : rows xs with
    | nil => simp [rows,prev]
    | cons h tail =>
      obtain ⟨y,n⟩:=h;by_cases eq : x=y <;> simp [rows,prev,eq]
  | pairs =>
    simp only [items]
    cases xs with
    | nil => change 0≤1 ∧ 1≤0+1;decide
    | cons y ys =>
      by_cases test : side x && !side y
      · have sy : side y=false := by simpa using (Bool.and_eq_true_iff.mp test).2
        rw [halfItems,if_pos test,halfKeep side ys sy];simp
      · rw [halfItems,if_neg test];simp

private theorem scan (mode : Pass) {R src last} (w : ℕ → ℕ) (side : ℕ → Bool) (pre rest : List ℕ) (s : NatState)
    (lo : 128 ≤ src) (cap : last<R) (free : src+3*(pre.length+rest.length)+6*pre.length ≤ s.mem 59)
    (small : ∀z∈pre++rest,z<R) (raw : mass w (pre++rest)<R)
    (base : s.mem 58=src) (cur : s.mem 57=src+3*pre.length) (end' : s.mem 60=last)
    (input : wordsAt s.mem src (source w side (pre++rest))) (size : s.mem 59+6*(items mode side rest).length=last)
    (old : wordsAt s.mem (s.mem 59) (records w (items mode side rest))) :
    ∃ (cost : ℕ) (d : NatState),cost≤16*pre.length+1 ∧ BEval R (program mode) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 57=src ∧ d.mem 59 ≤ s.mem 59 ∧ d.mem 59+6*(items mode side (pre++rest)).length=last ∧
      wordsAt d.mem (d.mem 59) (records w (items mode side (pre++rest))) ∧
      ∀j,j≠57 → j≠59 → (j<d.mem 59 ∨ last≤j) → d.mem j=s.mem j := by
  induction pre using List.reverseRecOn generalizing rest s with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    refine ⟨1,s,by decide,Executes.stop (a:=reg 58) (b:=reg 57) (s:=s)
      ⟨regVal (by decide) (by omega),regVal (by decide) (by omega)⟩ (by change s.mem 57 ≤ s.mem 58;omega),rfl,rfl,cur,le_rfl,size,old,fun _ _ _ _ => rfl⟩
  | append_singleton pre x ih =>
    let p:=src+3*pre.length
    let u:=s.put 57 p
    have oldInput : (pre++[x])++rest=pre++(x::rest) := by simp
    rw [oldInput] at input small raw ⊢
    simp only [List.length_append,List.length_singleton] at free cur ⊢
    have uf {j : ℕ} (hj : j≠57) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne hj]
    have u57 : u.mem 57=p := by simp [u,NatState.put]
    have u59 := uf (by decide : 59≠57)
    have u60 := (uf (by decide : 60≠57)).trans end'
    have down : BEval R (.set 57 (reg 57-3)) s 1 u := by
      change BEval _ _ _ _ (s.put 57 p);rw [show p=s.mem 57-3 by dsimp [p];omega]
      exact .set ⟨regVal (by decide) (by omega),by change 3<R;omega⟩
    have uin : wordsAt u.mem src (source w side (pre++(x::rest))) := arrChange input (fun j hj _ => uf (by omega))
    have push : source w side (pre++(x::rest))=source w side pre++source w side (x::rest) := by simp [source,List.flatMap_append]
    rw [push] at uin
    have data:= (arrCat.mp uin).2
    rw [sourceLen] at data
    have srcFit : mass w (x::rest)<R := by simp [mass,List.map_append,List.sum_append] at raw ⊢;omega
    have localSmall (z : ℕ) (hz : z∈x::rest) := small z (List.mem_append_right _ hz)
    have old' := arrChange old (m':=u.mem) (fun j hj _ => uf (by omega))
    have here : Stage R 10 (step mode) u last w (items mode side (x::rest)) := by
      cases mode
      · exact runRow rest w side u u57 u59 u60 (by dsimp [p];omega) (by dsimp [p];omega) cap localSmall srcFit data size old'
      · exact pairRow rest w side u u57 u59 u60 (by dsimp [p];omega) (by dsimp [p];omega) cap localSmall srcFit data size old'
    obtain ⟨m,v,mt,act,vi,vo,sz,rec,frame⟩:=here
    have growth:=diffLen mode side x rest
    have low : 128 ≤ v.mem 59 := by omega
    have v57 := (frame 57 (by decide) (Or.inl (by omega))).trans u57
    have v58 := (frame 58 (by decide) (Or.inl (by omega))).trans ((uf (by decide)).trans base)
    have v60 := (frame 60 (by decide) (Or.inl (by omega))).trans u60
    have room : src+3*(pre.length+(x::rest).length)+6*pre.length ≤ v.mem 59 := by simp;omega
    have vin : wordsAt v.mem src (source w side (pre++(x::rest))) := by
      apply arrChange input;intro j hj top
      rw [sourceLen,List.length_append] at top
      exact (frame j (by omega) (Or.inl (by omega))).trans (uf (by omega))
    obtain ⟨n,d,nt,run,di,do',d57,d59',d59,out,df⟩:=ih (x::rest) v room small raw v58 v57 v60 vin sz rec
    refine ⟨_,d,by omega,Executes.more (a:=reg 58) (b:=reg 57) (s:=s)
      ⟨regVal (by decide) (by omega),regVal (by decide) (by omega)⟩ (by change s.mem 58<s.mem 57;omega) (.seq down act) run,
      di.trans vi,do'.trans vo,d57,by omega,d59,out,?_⟩
    intro j n57 n59 range
    exact (df j n57 n59 range).trans ((frame j n59 (by omega)).trans (uf n57))

private theorem room (mode : Pass) : (program mode).room := by
  cases mode <;> unfold program step <;> dsimp [runStep,pairStep,prepend,runFields,keepFields,pairFields,growRun,emitFields,cell,pointer,Cmd.room,Expr.need] <;> (repeat' apply And.intro) <;> decide

theorem solution : NativeFormationSpec := by
  refine ⟨?_,room⟩
  intro mode R src last w side xs s lo free cap raw small b c d e input
  have empty : items mode side []=[] := by cases mode <;> rfl
  obtain ⟨n,v,nt,act,di,do',v57,_,sz,out,fr⟩:=scan mode w side xs [] s lo cap (by simp;omega) (by simpa) (by simpa) b c e
    (by simpa) (by rw [empty];simpa using d) (by rw [empty];intro i hi;change i<0 at hi;omega)
  exact ⟨n,v,nt,act,di,do',v57,by simpa using sz,by simpa using out,fr⟩
