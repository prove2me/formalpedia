-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_query_letter_descriptors
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:51:27.778192+00:00
-- url     : https://prove2.me/submissions/98f19f42-9078-473b-a75f-86eae0839836

import Definitions.hex_bf.hex_50.Def_DynApproxIdx_Main_NativeQueryLetterDescriptors

open DynApproxIdx.Main DynApproxIdx.Main.NativeQueryLetterDescriptors DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt records triple descriptor)
open DynApproxIdx.Main.SignatureArena (emitFields pointer)
set_option maxHeartbeats 1500000

private theorem fitReg {R j v : ℕ} {u : NatState} (idx : j < 64) (fit : v < R) (atJ : u.mem j=v) :
    (reg j).small R u.mem := ⟨Or.inl idx,atJ.symm ▸ fit⟩
private theorem preserveReg (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]
private theorem assign {R r v : ℕ} {u : NatState} {e : Expr} (fit : e.small R u.mem) (eq : e.eval u.mem=v) :
    BEval R (.set r e) u 1 (u.put r v) := by subst v;exact .set fit

private theorem rowEmit {R dst : ℕ} (off : ℕ) (es : List Expr) (s : NatState)
    (floor : 128 ≤ dst) (space : dst+off+es.length < R) (cursor : s.mem 59=dst)
    (known : ∀e∈es,(e.small R s.mem) ∧ (∀m, (∀j,j < 64 → m j=s.mem j) → e.eval m=e.eval s.mem ∧ e.small R m)) :
    ∃d,BEval R (emitFields 59 off es) s es.length d ∧
      wordsAt d.mem (dst+off) (es.map (·.eval s.mem)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j < dst+off ∨ dst+off+es.length ≤ j → d.mem j=s.mem j := by
  induction es generalizing off s with
  | nil => exact ⟨s,.skip _,(by simp [wordsAt]),rfl,rfl,fun _ _=>rfl⟩
  | cons e es ih =>
    let val:=e.eval s.mem
    let u:=s.put (dst+off) val
    have addr : (pointer 59 off).eval s.mem=dst+off := by change s.mem 59+off=_;rw [cursor]
    have addrFit : (pointer 59 off).small R s.mem := ⟨fitReg (by decide) (by omega) cursor,by change off < R;omega⟩
    have write : BEval R (.store (pointer 59 off) e) s 1 u := by
      change BEval R _ s 1 (s.put (dst+off) (e.eval s.mem))
      rw [←addr]
      exact .store addrFit (Or.inr (by rw [addr];omega)) (known _ (by simp)).1
    have regs (j : ℕ) (tiny : j < 64) : u.mem j=s.mem j := preserveReg _ _ _ j (by omega)
    have next (x : Expr) (h : x∈es) := (known x (List.mem_cons_of_mem _ h)).2 u.mem regs
    have vals : es.map (·.eval u.mem)=es.map (·.eval s.mem) := List.map_congr_left (fun x h=>(next x h).1)
    obtain ⟨d,tr,atVals,di,doo,frame⟩:=ih (off+1) u (by simp at space;omega) ((regs _ (by decide)).trans cursor)
      (fun x h=>⟨(next x h).2,fun m keep=>by rw [(next x h).1];exact (known x (List.mem_cons_of_mem _ h)).2 m (fun j lo=>(keep _ lo).trans (regs _ lo))⟩)
    have both : BEval R (emitFields 59 off (e::es)) s (1+es.length) d := .seq write tr
    refine ⟨d,by simpa only [List.length_cons,Nat.add_comm] using both,?_,di,doo,?_⟩
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,frame _ (Or.inl (by omega))];simp [u,NatState.put,val]
      | succ i =>
        rw [vals] at atVals
        have tail : i<(es.map (·.eval s.mem)).length := by simpa using hi
        have w := atVals i tail
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using w
    · intro j keep
      have offCell : j≠dst+off := by simp at keep;omega
      exact (frame _ (by simp at keep;omega)).trans (preserveReg _ _ _ j offCell)

private theorem knownWord {R x : ℕ} {s : NatState} (two : 1 < R) (value : x < R) (atX : s.mem 46=x) :
    ∀e∈([0,reg 46,0,1,1,0] : List Expr), e.small R s.mem ∧
      (∀m, (∀j,j < 64 → m j=s.mem j) → e.eval m=e.eval s.mem ∧ e.small R m) := by
  intro e h
  simp at h
  have h' : e=0 ∨ e=reg 46 ∨ e=1 := by tauto
  rcases h' with h|h|h <;> subst e
  · exact ⟨by change 0 < R;omega,fun _ _=>⟨rfl,by change 0 < R;omega⟩⟩
  · refine ⟨fitReg (by decide) value atX,?_⟩
    intro m keep
    have z := keep 46 (by decide)
    exact ⟨z,Or.inl (by decide),(z.trans atX).symm ▸ value⟩
  · exact ⟨two,fun _ _=>⟨rfl,two⟩⟩

private theorem radixStep {R B x : ℕ} {u : NatState} (bFit : B < R) (xFit : x+1 < R)
    (old : u.mem 1=B) (atX : u.mem 46=x) :
    ∃ (c : ℕ) (v : NatState),c ≤ 2 ∧ BEval R raiseRadix u c v ∧ v.mem 1=max B (x+1) ∧ v.input=u.input ∧ v.output=u.output ∧
      ∀j,j≠1 → v.mem j=u.mem j := by
  have operands : (reg 46).small R u.mem ∧ (reg 1).small R u.mem :=
    ⟨fitReg (by decide) (by omega) atX,fitReg (by decide) bFit old⟩
  by_cases same : x < B
  · have cond : (reg 46).eval u.mem < (reg 1).eval u.mem := by change u.mem 46 < u.mem 1;omega
    exact ⟨1,u,by decide,.yes operands cond (.skip _),by simpa only [max_eq_left (show x+1 ≤ B by omega)] using old,rfl,rfl,fun _ _=>rfl⟩
  · let v:=u.put 1 (x+1)
    have cond : (reg 1).eval u.mem ≤ (reg 46).eval u.mem := by change u.mem 1 ≤ u.mem 46;omega
    have set : BEval R (.set 1 (reg 46+1)) u 1 v :=
      assign ⟨operands.1,by change 1 < R;omega⟩ (by change u.mem 46+1=x+1;rw [atX])
    exact ⟨2,v,by decide,.no operands cond set,by simp [v,NatState.put,max_eq_right (show B ≤ x+1 by omega)],rfl,rfl,preserveReg u 1 (x+1)⟩

private theorem stepOne {R a q B i x : ℕ} (u : NatState) (aLow : 128 ≤ a) (aFit : a+i < R) (qLow : 128 ≤ q) (qFit : q+6 < R)
    (bFit : B < R) (xFit : x+1 < R) (aReg : u.mem 16=a) (ptr : u.mem 59=q) (jReg : u.mem 61=i)
    (bReg : u.mem 1=B) (word : u.mem (a+i)=x) :
    ∃ (c : ℕ) (d : NatState),c ≤ 11 ∧ BEval R step u c d ∧ d.mem 59=q+6 ∧ d.mem 61=i+1 ∧ d.mem 1=max B (x+1) ∧
      wordsAt d.mem q (row x) ∧ d.input=u.input ∧ d.output=u.output ∧
      (∀j,j∉scratch → (j < q ∨ q+6 ≤ j) → d.mem j=u.mem j) := by
  let v:=u.put 46 x
  have two : 1 < R := by omega
  have exprEq : (reg 16+reg 61 : Expr).eval u.mem=a+i := by change u.mem 16+u.mem 61=_;rw [aReg,jReg]
  have fitSub : (reg 16+reg 61 : Expr).small R u.mem := ⟨fitReg (by decide) (by omega) aReg,fitReg (by decide) (by omega) jReg⟩
  have prior : BEval R readLetter u 1 v := by
    refine assign ⟨fitSub,?_⟩ ?_
    · rw [exprEq,word]
      exact ⟨Or.inr (by omega),by omega⟩
    · change u.mem ((reg 16+reg 61 : Expr).eval u.mem)=x
      rw [exprEq,word]
  obtain ⟨b,w,bb,raise,radix,wi,wo,heapW⟩:=radixStep bFit xFit
    ((preserveReg _ _ _ _ (by decide)).trans bReg) (by simp [v,NatState.put] : v.mem 46=x)
  have xAt : w.mem 46=x := (heapW _ (by decide)).trans (by simp [v,NatState.put])
  have qAt : w.mem 59=q := (heapW _ (by decide)).trans ((preserveReg _ _ _ _ (by decide)).trans ptr)
  obtain ⟨z,stored,words,zi,zo,heapZ⟩:=rowEmit 0 [0,reg 46,0,1,1,0] w qLow (by change q+6 < R;exact qFit) qAt
    (knownWord two (by omega) xAt)
  have writes : BEval R writeRow w 6 z := stored
  have afterStore (j : ℕ) (tiny : j < 64) : z.mem j=w.mem j := heapZ j (Or.inl (by omega))
  have z59 : z.mem 59=q := (afterStore _ (by decide)).trans qAt
  have z61 : z.mem 61=i := (afterStore _ (by decide)).trans ((heapW _ (by decide)).trans ((preserveReg _ _ _ _ (by decide)).trans jReg))
  let p:=z.put 59 (q+6)
  let d:=p.put 61 (i+1)
  have p61 : p.mem 61=i := (preserveReg _ _ _ _ (by decide)).trans z61
  have nextRow : BEval R (.set 59 (reg 59+6)) z 1 p :=
    assign ⟨fitReg (by decide) (by omega) z59,by change 6 < R;omega⟩ (by change z.mem 59+6=q+6;rw [z59])
  have nextLetter : BEval R (.set 61 (reg 61+1)) p 1 d :=
    assign ⟨fitReg (by decide) (by omega) p61,two⟩ (by change p.mem 61+1=i+1;rw [p61])
  have pp (j : ℕ) (no59 : j≠59) (no61 : j≠61) : d.mem j=z.mem j :=
    (preserveReg _ _ _ _ no61).trans (preserveReg _ _ _ _ no59)
  refine ⟨1+(b+(6+(1+1))),d,by omega,.seq prior (.seq raise (.seq writes (.seq nextRow nextLetter))),
    (preserveReg _ _ _ _ (by decide)).trans (by simp [p,NatState.put]),by simp [d,NatState.put],
    (pp _ (by decide) (by decide)).trans ((afterStore _ (by decide)).trans radix),?_,
    zi.trans wi,zo.trans wo,?_⟩
  · intro j jb
    rw [pp _ (by omega) (by omega)]
    simpa [row,xAt,Expr.eval] using words j jb
  · intro j off apart
    have low : j≠1 ∧ j≠46 ∧ j≠59 ∧ j≠60 ∧ j≠61 := by simpa [scratch] using off
    exact (pp _ low.2.2.1 low.2.2.2.2).trans ((heapZ _ apart).trans ((heapW _ low.1).trans (preserveReg _ _ _ _ low.2.1)))

private theorem mergeWords {m : ℕ→ℕ} {q : ℕ} {front back : List ℕ}
    (a : wordsAt m q front) (b : wordsAt m (q+front.length) back) :
    wordsAt m q (front++back) := by
  intro i hi
  by_cases left : i < front.length
  · simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left left] using a i left
  · have right : i-front.length < back.length := by simp at hi;omega
    have eq : q+i=q+front.length+(i-front.length) := by omega
    rw [eq,b _ right]
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (by omega : front.length ≤ i)]
private theorem loopFrom {R a : ℕ} (P xs : List ℕ) (i q B : ℕ) (s : NatState)
    (lo : 128 ≤ a) (order : a+P.length ≤ q) (cap : q+6*xs.length < R)
    (suffix : P.drop i=xs) (total : i+xs.length=P.length) (radix : B < R) (letters : ∀j∈P,j+1 < R)
    (codes : wordsAt s.mem a P) (length : s.mem 0=P.length) (src : s.mem 16=a)
    (ptr : s.mem 59=q) (rank : s.mem 61=i) (bReg : s.mem 1=B) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 12*xs.length+1 ∧ BEval R loop s cost d ∧ d.mem 59=q+6*xs.length ∧
      d.mem 1=finalRadix B xs ∧ wordsAt d.mem q (xs.flatMap row) ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,j∉scratch → (j < q ∨ q+6*xs.length ≤ j) → d.mem j=s.mem j) := by
  induction xs generalizing i q B s with
  | nil =>
    simp at total
    have iFit : i < R := by omega
    have nFit : P.length < R := by omega
    have fits : (reg 61).small R s.mem ∧ (reg 0).small R s.mem :=
      ⟨fitReg (by decide) iFit rank,fitReg (by decide) nFit length⟩
    have stopped : (reg 0).eval s.mem ≤ (reg 61).eval s.mem := by change s.mem 0 ≤ s.mem 61;omega
    exact ⟨1,s,by decide,.stop fits stopped,by simpa using ptr,bReg,
      (by simp [wordsAt]),rfl,rfl,fun _ _ _=>rfl⟩
  | cons x xs ih =>
    have jFit : i < P.length := by simp at total;omega
    have qEnd : q+6 < R := by simp [Nat.mul_succ] at cap;omega
    have head : P[i]=x := by
      have eq := List.drop_eq_getElem_cons jFit
      rw [suffix] at eq
      exact (List.cons.inj eq).1.symm
    have letter : x+1 < R := letters x (head ▸ List.getElem_mem ..)
    have word : s.mem (a+i)=x := by rw [codes _ jFit];simpa [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem jFit] using head
    obtain ⟨c,u,cb,one,qNext,jNext,newRadix,newRow,ui,uo,heapU⟩:=
      stepOne s lo (by omega) (by omega) qEnd radix letter src ptr rank bReg word
    have keep (j : ℕ) (h : j < q) (r : j∉scratch) : u.mem j=s.mem j := heapU _ r (.inl h)
    have keepCodes : wordsAt u.mem a P := by
      intro j jj
      rw [keep _ (by omega) (by simp [scratch];omega)]
      exact codes j jj
    have keepLen: u.mem 0=P.length := (keep _ (by omega) (by decide)).trans length
    have keepSrc: u.mem 16=a := (keep _ (by omega) (by decide)).trans src
    have newEnd : q+6+6*xs.length < R := by simp only [List.length_cons,Nat.mul_succ] at cap;omega
    have dropRest : P.drop (i+1)=xs := by
      rw [←List.drop_drop,suffix]
      rfl
    obtain ⟨l,d,lb,rest,dst,endRadix,tail,di,doo,heapD⟩:=ih (i+1) (q+6) (max B (x+1)) u (by omega)
      newEnd dropRest (by simp at total;omega) (max_lt radix letter) keepCodes keepLen keepSrc qNext jNext newRadix
    have fits : (reg 61).small R s.mem ∧ (reg 0).small R s.mem :=
      ⟨fitReg (by decide) (by omega) rank,fitReg (by decide) (by omega) length⟩
    have cont : (reg 61).eval s.mem < (reg 0).eval s.mem := by change s.mem 61 < s.mem 0;omega
    have bound : 1+c+l≤12*(x::xs).length+1 := by simp [Nat.mul_succ];omega
    refine ⟨1+c+l,d,bound,.more fits cont one rest,?_,endRadix,?_,di.trans ui,doo.trans uo,?_⟩
    · simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using dst
    · have saved : wordsAt d.mem q (row x) := by
        intro j h
        have j6 : j < 6 := h
        rw [heapD _ (by simp [scratch];omega) (.inl (by omega))]
        exact newRow j h
      exact mergeWords saved tail
    · intro j no off
      simp only [List.length_cons,Nat.mul_succ] at off
      exact (heapD _ no (by omega)).trans (heapU _ no (by omega))

theorem solution : NativeQueryLetterDescriptors.Spec := by
  constructor
  · intro R a q B P s ready
    obtain ⟨aLo,qLo,cap⟩:=ready.region
    obtain ⟨length,raw,dst,radix⟩:=ready.slots
    obtain ⟨bFit,letters⟩:=ready.radix
    let t:=s.put 59 q
    let u:=t.put 61 0
    have init : BEval R start s 2 u := .seq (assign (fitReg (by decide) (by omega) dst) dst) (.set (by change 0 < R;omega))
    have same (j : ℕ) (safe : j≠59 ∧ j≠61) : u.mem j=s.mem j :=
      (preserveReg _ _ _ _ safe.2).trans (preserveReg _ _ _ _ safe.1)
    have input : wordsAt u.mem a P := by intro j h;rw [same _ (by omega)];exact ready.pattern j h
    obtain ⟨c,v,cb,scan,placed,updated,buf,vi,vo,heapV⟩:=loopFrom P P 0 q B u aLo qLo cap rfl (by simp)
      bFit letters input ((same _ (by decide)).trans length) ((same _ (by decide)).trans raw)
      ((preserveReg _ _ _ _ (by decide)).trans (by simp [t,NatState.put])) (by simp [u,NatState.put]) ((same _ (by decide)).trans radix)
    let w:=v.put 60 (q+6*P.length)
    let d:=w.put 59 q
    have stored : BEval R (.set 60 (reg 59)) v 1 w := assign (fitReg (by decide) cap placed) placed
    have vDst : v.mem 17=q := (heapV _ (by decide) (.inl (by omega))).trans ((same _ (by decide)).trans dst)
    have wDst : w.mem 17=q := (preserveReg _ _ _ _ (by decide)).trans vDst
    have rewound : BEval R (.set 59 (reg 17)) w 1 d := assign (fitReg (by decide) (by omega) wDst) wDst
    have unchanged (j : ℕ) (safe : j≠59 ∧ j≠60) : d.mem j=v.mem j :=
      (preserveReg _ _ _ _ safe.1).trans (preserveReg _ _ _ _ safe.2)
    refine ⟨2+(c+2),d,by omega,.seq init (.seq scan (.seq stored rewound)),(unchanged _ (by decide)).trans updated,
      by simp [d,NatState.put],(preserveReg _ _ _ _ (by decide)).trans (by simp [w,NatState.put]),?_,vi,vo,?_⟩
    · intro width
      have eq : records width (items P)=P.flatMap row := by simp only [records,items,List.flatMap_map,Function.comp_def];rfl
      rw [eq]
      intro j hj
      rw [unchanged _ (by omega)]
      exact buf j hj
    · intro j regs addr
      have off : j≠1 ∧ j≠46 ∧ j≠59 ∧ j≠60 ∧ j≠61 := by simpa [scratch] using regs
      exact (unchanged _ ⟨off.2.2.1,off.2.2.2.1⟩).trans ((heapV _ regs addr).trans (same _ ⟨off.2.2.1,off.2.2.2.2⟩))
  · dsimp [program,start,loop,step,readLetter,raiseRadix,writeRow,finish,emitFields,pointer,Cmd.room,Expr.need]
    decide
