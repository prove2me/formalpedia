-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_materializes_open_log
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:27.362152+00:00
-- url     : https://prove2.me/submissions/293dd942-6d81-48a2-9b4f-3f3b3c09ba18

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Theorems.hex_ca.hex_0e.Thm_DynApproxIdx_Main_native_fifo_stages_arrival

open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem writeRead {w b start i : ℕ} (f : (ℕ×ℕ)→₀BitVec w) (xs : List ℕ) (j : ℕ) :
    let g:=(xs.zipIdx j).foldl (fun (g : (ℕ×ℕ)→₀BitVec w) x=>g.update (b,start+x.2) (BitVec.ofNat w x.1)) f
    g (b,i)=if inSpan (start+j) xs.length i then BitVec.ofNat w (xs[i-(start+j)]?.getD 0) else f (b,i):=by
  induction xs generalizing f j with
  | nil=>simp [inSpan]
  | cons x xs ih=>
    simp only [List.zipIdx_cons,List.foldl_cons,List.length_cons]
    rw [ih]
    by_cases atHead:i=start+j
    · subst i;simp [inSpan,show ¬start+(j+1) ≤ start+j by omega]
    · have off : (b,i)≠(b,start+j):=by simpa using atHead
      rw [Finsupp.update_apply,if_neg off]
      by_cases inside:inSpan (start+(j+1)) xs.length i
      · have allIn:inSpan (start+j) (xs.length+1) i:=by unfold inSpan at *;omega
        have pred : i-(start+j)=(i-(start+(j+1)))+1:=by unfold inSpan at inside;omega
        simp [inside,allIn,pred]
      · have out:¬inSpan (start+j) (xs.length+1) i:=by unfold inSpan at *;omega
        simp [inside,out]
private theorem planCount (n : ℕ) (edits : List Op) : (TextScan.editPlans n edits).length=edits.length :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons o os ih=>simp [TextScan.editPlans,ih]
private theorem planSnoc (n : ℕ) (edits : List Op) (o : Op) :
    TextScan.editPlans n (edits++[o])= TextScan.editPlans n edits++[TextScan.ofOp (edits.foldl TextScan.nextLength n) o] :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons x xs ih=>simp [TextScan.editPlans,List.foldl_cons,ih]
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega
private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem queueOther {w b tail i : ℕ} (f : (ℕ×ℕ)→₀BitVec w) (v : QueueSlot w)
    (ne1 : b≠queueBank) (ne2:b≠queueBank+1) (ne3:b≠queueBank+2) :
    queueWrite f queueBank tail v (b,i)=f (b,i):=by simp [queueWrite,Finsupp.update_apply,ne1,ne2,ne3]
private theorem extendLog {w base size n : ℕ} {c d : Config w} {xs : List Op} {o : Op}
    (h : EditArray c base size n xs) (room : 7*(xs.length+1)  ≤  size)
    (newSize:(TextScan.ofOp (xs.foldl TextScan.nextLength n) o).length=3)
    (write : let plan:=TextScan.ofOp (xs.foldl TextScan.nextLength n) o;let ws:=plan.length::TextScan.words plan;
      ∀ i,d.mem i=if inSpan (base+7*xs.length) ws.length i then BitVec.ofNat w (ws[i-(base+7*xs.length)]?.getD 0) else c.mem i) :
    EditArray d base size n (xs++[o]) :=by
  let p:=TextScan.ofOp (xs.foldl TextScan.nextLength n) o
  let ws:=p.length::TextScan.words p
  have plen:p.length=3:=newSize
  have wlen:ws.length=7:=by simp [ws,wordsLength,plen]
  change ∀ i,d.mem i=if inSpan (base+7*xs.length) ws.length i then BitVec.ofNat w (ws[i-(base+7*xs.length)]?.getD 0) else c.mem i at write
  have outside (i : ℕ) (no:¬inSpan (base+7*xs.length) 7 i):d.mem i=c.mem i:=by rw [write,if_neg (by rwa [wlen])]
  have get (j : ℕ) (hj:j<7) : d.mem (base+7*xs.length+j)=BitVec.ofNat w (ws[j]?.getD 0):=by
    rw [write,if_pos (by unfold inSpan;omega),Nat.add_sub_cancel_left]
  have newSlot:ScanSlot d (base+7*xs.length) 7 p:=by
    refine ⟨by omega,?_,?_,?_⟩
    · simpa [ws] using get 0 (by decide)
    · intro j hj;have wl:=wordsLength p;have addr:base+7*xs.length+1+j=base+7*xs.length+(j+1):=by omega
      rw [addr];simpa [ws] using get (j+1) (by omega)
    · intro j lo hi;omega
  obtain ⟨_,slots,tail⟩:=h
  have snoc:(xs++[o]).length=xs.length+1:=by simp
  refine ⟨by rwa [snoc],?_,?_⟩
  · intro j f hj
    rw [planSnoc] at hj
    by_cases below:j<xs.length
    · rw [List.getElem?_append_left (by rwa [planCount])] at hj
      apply slotCongr (slots j f hj);intro i inside;exact outside i (by unfold inSpan at *;omega)
    · rw [List.getElem?_append_right (by rw [planCount];omega),planCount] at hj
      by_cases eq:j=xs.length
      · subst j;have same:p=f:=Option.some.inj (by simpa using hj);rw [←same,Nat.mul_comm xs.length 7];exact newSlot
      · have oob:1  ≤  j-xs.length:=by omega
        rw [List.getElem?_eq_none (by simpa using oob)] at hj;contradiction
  · rw [snoc]
    intro i hi;rw [outside _ (by unfold inSpan;omega)]
    have val:=tail (7+i) (by omega)
    convert val using 2;omega

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (o : Op) (n base size tail : ℕ) (xs : List Op),
      let cur:=xs.foldl TextScan.nextLength n;let next:=xs++releasedEdit (some o);
      EditArray (workerView c 0) base size n xs → 7*next.length ≤ size →
      IngressParsed c o (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength cur o) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w xs.length →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*xs.length+7<2^w → tail+1<2^w →
      (∀ i x,o=.ins i x → i ≤ cur) → (∀ i,o=.del i → i<cur) →
      ∃ steps,steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ EditArray (workerView d 0) base size n next ∧
        (∀ i,¬inSpan (base+7*xs.length) (7*(releasedEdit (some o)).length) i → d.cells (snapshotBank,i)=c.cells (snapshotBank,i)) ∧
        (∀ j ≤ steps,¬BankCompleted L (bankRun L ω c j)) ∧
        ∀ j ≤ steps,(bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 :=by
  intro L loc w ω c o n base size tail xs cur newEdits old room parse len one zero two three seven log count ht q1 width fits tFits vi vd
  obtain ⟨steps,fast,pc,cells,_,_,_,_,_,_,_,running,space⟩:=native_fifo_stages_arrival linked R cap slice w ω c o cur base xs.length tail
    parse len one zero two three seven log count ht q1 width fits tFits vi vd
  let d:=bankRun L ω c steps
  refine ⟨steps,fast,pc,?_,?_,running,space⟩
  · cases o with
    | ins i x=>
      change EditArray (workerView d 0) base size n (xs++[Op.ins i x])
      apply extendLog old (by simpa [newEdits,releasedEdit] using room) (by rfl)
      dsimp only;intro j
      change d.cells (snapshotBank,j)=_
      rw [show d.cells=_ from cells,queueOther _ _ (by decide) (by decide) (by decide)]
      simpa only [Nat.add_zero,if_true,cur,workerView] using writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.ins i x)).length::TextScan.words (TextScan.ofOp cur (.ins i x))) 0
    | del i=>
      have valid:i<cur:=vd i rfl
      change EditArray (workerView d 0) base size n (xs++[Op.del i])
      apply extendLog old (by simpa [newEdits,releasedEdit] using room) (by simp [TextScan.ofOp,show i<xs.foldl TextScan.nextLength n from valid])
      dsimp only;intro j
      change d.cells (snapshotBank,j)=_
      rw [show d.cells=_ from cells,queueOther _ _ (by decide) (by decide) (by decide)]
      simpa only [Nat.add_zero,if_true,cur,workerView] using writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.del i)).length::TextScan.words (TextScan.ofOp cur (.del i))) 0
    | qry kind pat=>
      change EditArray (workerView d 0) base size n (xs++[]);rw [List.append_nil]
      have same:workerView d 0=workerView c 0:=by change d.cells=c.cells at cells;simp [workerView,cells]
      rw [same];exact old
  · intro j outside
    change d.cells (snapshotBank,j)=c.cells (snapshotBank,j)
    cases o with
    | ins i x=>
      rw [show d.cells=_ from cells,queueOther _ _ (by decide) (by decide) (by decide)]
      have bound:=writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.ins i x)).length::TextScan.words (TextScan.ofOp cur (.ins i x))) 0
      simpa [wordsLength,TextScan.ofOp,show ¬inSpan (base+7*xs.length) 7 j from by simpa [releasedEdit] using outside] using bound
    | del i=>
      rw [show d.cells=_ from cells,queueOther _ _ (by decide) (by decide) (by decide)]
      have bound:=writeRead (b:=snapshotBank) (start:=base+7*xs.length) (i:=j) c.cells ((TextScan.ofOp cur (.del i)).length::TextScan.words (TextScan.ofOp cur (.del i))) 0
      simpa [wordsLength,TextScan.ofOp,vd i rfl,show ¬inSpan (base+7*xs.length) 7 j from by simpa [releasedEdit] using outside] using bound
    | qry kind pat=>change d.cells=c.cells at cells;rw [cells]
