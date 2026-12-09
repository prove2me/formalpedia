-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_preserves_open_log_while_suspended
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:48:40.641319+00:00
-- url     : https://prove2.me/submissions/f9d56473-b55a-433d-b66b-9a3cf3b4c9ed

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Theorems.hex_f2.hex_e2.Thm_DynApproxIdx_Main_native_fifo_worker_open_log_isolation
import Theorems.hex_f3.hex_f0.Thm_DynApproxIdx_Main_native_fifo_snapshot_slice

open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
private theorem planCount (n : ℕ) (edits : List Op) : (TextScan.editPlans n edits).length=edits.length :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons o os ih=>simp [TextScan.editPlans,ih]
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
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)

private theorem logCongr {w b size n : ℕ} {c d : Config w} {edits : List Op}
    (h : EditArray c b size n edits) (eq : ∀ i,inSpan b size i → d.mem i=c.mem i) : EditArray d b size n edits :=by
  obtain ⟨len,slots,tail⟩:=h
  refine ⟨len,?_,?_⟩
  · intro j f hj
    have bound:=List.getElem?_eq_some_iff.mp hj |>.1
    rw [planCount] at bound
    apply slotCongr (slots j f hj)
    intro i hi;exact eq i (by unfold inSpan at *;omega)
  · apply zeroCongr tail
    intro i hi;exact eq _ (by unfold inSpan at *;omega)
private def patched {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (c : Config w) : Config w:=
  {c with mem:=fun i=>if inSpan a.active a.size i then f i else c.mem i}
private theorem sameRunning {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (s : Config w) :
    jobRunning seededSnapshot (patched a f s) ↔ jobRunning seededSnapshot s:=Iff.rfl
private theorem sameDone {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (s : Config w) :
    IsCompleted seededSnapshot (patched a f s) ↔ IsCompleted seededSnapshot s:=Iff.rfl
private theorem patchBudget {w base size n : ℕ} {a : Layout} (c : BankConfig w) (s : Config w) (xs : List Op)
    (b:a.active=base) (z:a.size=size) (log:EditArray (workerView c 0) base size n xs) :
    usedCells (patched a (fun i=>c.cells (snapshotBank,i)) s) ≤ usedCells s+(7*xs.length:ℕ) :=by
  let keys:=Finset.Ico base (base+7*xs.length)
  have sub:{i:ℕ | (patched a (fun i=>c.cells (snapshotBank,i)) s).mem i≠0}⊆{i:ℕ | s.mem i≠0}∪(keys:Set ℕ):=by
    intro i nz;change (if inSpan a.active a.size i then c.cells (snapshotBank,i) else s.mem i)≠0 at nz
    by_cases inside:inSpan a.active a.size i
    · rw [if_pos inside] at nz
      apply Or.inr;change i∈Finset.Ico base (base+7*xs.length);rw [Finset.mem_Ico]
      rw [b,z] at inside
      refine ⟨inside.1,?_⟩
      by_contra nf
      have address:i=base+7*xs.length+(i-(base+7*xs.length)):=by omega
      have zero:=log.2.2 (i-(base+7*xs.length)) (by unfold inSpan at inside;omega)
      exact nz (by change c.cells (snapshotBank,_)=0 at zero;rwa [←address] at zero)
    · exact Or.inl (by rwa [if_neg inside] at nz)
  calc
    _ ≤ ({i:ℕ | s.mem i≠0}∪(keys:Set ℕ)).encard:=Set.encard_mono sub
    _ ≤ usedCells s+(keys:Set ℕ).encard:=Set.encard_union_le _ _
    _=usedCells s+(7*xs.length:ℕ):=by rw [Set.encard_coe_eq_coe_finsetCard];simp [keys]

theorem solution (linked : LinkedProgramSpec) (core : SourceCoroutineSpec) (R : Program) (cap slice : ℕ)
    (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (swapped : Bool) (old now : ℕ) (T : List ℕ)
    (edits openEdits : List Op) (current:2 ≤ now) (oldFits:old ≤ maxLen k σ) (nowFits:now ≤ maxLen k σ)
    (arrivals:edits.length ≤ phaseLength old) (ω η : ℕ→BitVec w) (origin : Config w) (c : BankConfig w)
    (j n quota service logLength : ℕ) (ready : Bool) :
    let L:=program R cap slice;let loc:=address R cap slice;let a:=physical w swapped
    let v:=run seededSnapshot η origin;let deadline:=((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now))
    Seed a origin T edits → j+n ≤ deadline → (v j).input=[] →
    (∀ i<n,jobRunning seededSnapshot (v (j+i))) → IsCompleted seededSnapshot (v (j+n)) →
    c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.workReady=(if ready then 1 else 0) → c.cpu.mem Reg.workQuota=BitVec.ofNat w quota →
    c.cpu.mem Reg.service=BitVec.ofNat w service → quota+service+2<2^(w-1) →
    SourcePCMarks c (workerMarks R) seededSnapshot.length (v j).pc →
    (∀ i,¬inSpan a.active a.size i → c.cells (snapshotBank,i)=(v j).mem i) →
    EditArray (workerView c 0) a.active a.size logLength openEdits →
    let executed:=if ready then 0 else if service=0 then min n quota else n
    let completed:=ready || decide (n<quota ∨ service≠0)
    ∃ ticks,ticks ≤ 300*(executed+2) ∧ let d:=bankRun L ω c ticks;
      d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=(if completed then 1 else 0) ∧
      SourcePCMarks d (workerMarks R) seededSnapshot.length (v (j+executed)).pc ∧
      (∀ i,d.cells (snapshotBank,i)=if inSpan a.active a.size i then c.cells (snapshotBank,i) else (v (j+executed)).mem i) ∧
      EditArray (workerView d 0) a.active a.size logLength openEdits ∧
      (∀ b≠snapshotBank,∀ i,d.cells (b,i)=c.cells (b,i)) ∧
      (∀ i,2 ≤ i → i≠Reg.tmp → i≠Reg.remaining → i≠Reg.workReady →
        (i<workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ i) →d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
      (∀ t ≤ ticks,¬BankCompleted L (bankRun L ω c t)) ∧
      ∀ t ≤ ticks,∃ i ≤ executed, ((bankRun L ω c t).cells.support.card:ℕ∞) ≤
        (otherBankCells c snapshotBank:ℕ∞)+usedCells (v (j+i))+(7*openEdits.length+1:ℕ) :=by
  intro L loc a v deadline seed fit empty running done pc one zero flag q hService sFits marks memory log executed completed
  let f:=fun i=>c.cells (snapshotBank,i)
  let s:=patched a f (v j)
  have together (r : ℕ) (hr:r ≤ n) : run seededSnapshot η s r=patched a f (v (j+r)):=
    (native_fifo_worker_open_log_isolation k w σ wide swapped old now T edits current oldFits nowFits arrivals η origin seed).1 j r (by omega) f
  have actual (i : ℕ) : c.cells (snapshotBank,i)=s.mem i:=by
    change c.cells (snapshotBank,i)=(if inSpan a.active a.size i then f i else (v j).mem i)
    split <;>first | rfl | exact memory i (by assumption)
  have fs : ∀ i<n,jobRunning seededSnapshot (run seededSnapshot η s i):=by
    intro i hi;rw [together i (by omega),sameRunning];exact running i hi
  have fd:IsCompleted seededSnapshot (run seededSnapshot η s n):=by rw [together n le_rfl,sameDone];exact done
  obtain ⟨ticks,clock,stage,ready',marks',mem,other,keep,input,output,coins,prior,space⟩:=
    native_fifo_snapshot_slice linked core R cap slice w ω η c s quota service n ready pc one zero flag q hService sFits marks actual empty fs fd
  have amount:executed ≤ n:=by dsimp only [executed];split_ifs <;>first | exact Nat.min_le_left _ _ | omega
  let d:=bankRun L ω c ticks
  have full:∀ i,d.cells (snapshotBank,i)=if inSpan a.active a.size i then f i else (v (j+executed)).mem i:=by
    intro i;exact (mem i).trans (congrArg (fun (x:Config w)=>x.mem i) (together executed amount))
  refine ⟨ticks,clock,stage,ready',?_,full,?_,other,keep,input,output,coins,prior,?_⟩
  · change SourcePCMarks d (workerMarks R) seededSnapshot.length (run seededSnapshot η s executed).pc at marks'
    rw [together executed amount] at marks';exact marks'
  · apply logCongr log;intro i hi;exact (full i).trans (if_pos hi)
  · intro t ht;obtain ⟨i,hi,used⟩:=space t ht
    rw [together i (hi.trans amount)] at used
    have bound:=patchBudget (a:=a) c (v (j+i)) openEdits rfl rfl log
    refine ⟨i,hi,used.trans ?_⟩
    calc
      _ ≤ ((otherBankCells c snapshotBank:ℕ∞)+(usedCells (v (j+i))+(7*openEdits.length:ℕ)))+1:=by gcongr
      _=_:=by push_cast;ac_rfl
