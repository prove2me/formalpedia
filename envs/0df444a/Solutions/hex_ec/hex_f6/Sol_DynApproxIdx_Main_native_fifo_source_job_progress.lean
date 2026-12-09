-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_source_job_progress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:19.790684+00:00
-- url     : https://prove2.me/submissions/a6d2e23c-ab24-413e-9a6a-d4cb90c608ca

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)

private structure LinkedJob (R : Program) (L : BankProgram) (θ : JobLayout) : Prop where
  link : ∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?
  again : θ.advanced=θ.entry
  readAgain : θ.consumed=θ.entry
  base : 22 ≤ θ.base
  entry : ∀ j,L[θ.entry]?≠some (.core (.read j))
  returned : ∀ j,L[θ.blocked]?≠some (.core (.read j))
  trap : L[θ.stuck]?=some (.core (.jmp θ.stuck))

private theorem notBlocked {w : ℕ} (L : BankProgram) (c : BankConfig w) (pc : ℕ) (hp : c.cpu.pc=pc)
    (protect : ∀ j,L[pc]?≠some (.core (.read j))) : ¬BankCompleted L c := by
  rintro ⟨⟨i,cmd⟩,_⟩; rw [hp] at cmd;exact protect _ cmd

private theorem trapped {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (idx t : ℕ)
    (trap : L[idx]?=some (.core (.jmp idx))) (pc : (bankRun L ω c t).cpu.pc=idx) : ∀ j,¬BankCompleted L (bankRun L ω c j) := by
  let d:=bankRun L ω c t
  have pd:d.cpu.pc=idx:=pc
  have fixing (x : BankConfig w) (h:x.cpu.pc=idx) :bankStep L ω x=x := by
    cases x with
    | mk cpu cells=>
      cases cpu with
      | mk pc mem inp coins out written=>
        change pc=idx at h;subst pc
        simp [bankStep,step,trap,List.getElem?_map,BankInstr.coreOpcode]
  have fixed:bankStep L ω d=d:=fixing d pd
  have nb:¬BankCompleted L d:=notBlocked _ _ idx pc (fun j=>by rw [trap];intro bad;cases bad)
  intro j
  by_cases le:j ≤ t
  · exact noEarly L ω c t nb j le
  · obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ j)
    rw [hr,runAdd];change ¬BankCompleted L (bankRun L ω d r);rw [bankFixed _ _ _ fixed];exact nb

private theorem casesOfRun (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec)
    (R : Program) (L : BankProgram) (θ : JobLayout) (active : LinkedJob R L θ)
    (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ)
    (wide : 5 < 2^(w-1)) (raw : c.cpu.input.length+1 < 2^(w-1)) (hp:c.cpu.pc=θ.entry)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c θ.base R.length s.pc)
    (input:JobInput c s header) (bank:∀ a,c.cells (θ.bank,a)=s.mem a)
    (coins:∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) :
      (∀ n, IsCompleted R (run R η s n) → (∀ i < n,¬IsCompleted R (run R η s i)) →
        let v:=run R η s n;
        ∃ t, n ≤ t ∧ t ≤ (n+1)*(R.length+25) ∧ let d:=bankRun L ω c t;
          d.cpu.pc=θ.blocked ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output++(if θ.expose then v.output.drop s.output.length else []) ∧
          d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧ SourcePCMarks d θ.base R.length v.pc ∧
          (∀ a,d.cells (θ.bank,a)=v.mem a) ∧ (∀ b'≠θ.bank,∀ a,d.cells (b',a)=c.cells (b',a)) ∧
          (∀ (i : ℕ), 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < θ.base ∨ θ.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
          ∀ j ≤ t, ¬BankCompleted L (bankRun L ω c j) ∧ ∃ i ≤ n, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c θ.bank:ℕ∞)+usedCells (run R η s i)+1) ∧
      ((∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t)) := by
  classical
  let simulate:=jobs θ R L active.link active.again active.readAgain w ω η c s header active.base wide raw hp one zero marks input bank
  constructor
  · intro n done early
    have working:=sourceBefore R η s n done early
    obtain ⟨t,lo,hi,pc,tag,⟨h,hh⟩,_,data,frame,regs,out,pos,space⟩:=simulate n true working (fun _=>done) (fun i _ z=>coins i z)
    change (bankRun L ω c t).cpu.pc=θ.blocked at pc
    have words:=hh.2.2.2.2
    rw [done.2] at words
    have inputEnd: (bankRun L ω c t).cpu.input=[] := (List.append_eq_nil_iff.mp words.symm).2
    exact ⟨t,lo,hi,pc,inputEnd,out,pos,tag,data,frame,regs,fun j hj=>⟨noEarly _ _ _ _ (notBlocked _ _ _ pc active.returned) j hj,space j hj⟩⟩
  · intro diverges
    by_cases stopped : ∃ n,¬jobRunning R (run R η s n)
    · let n:=Nat.find stopped
      let v:=run R η s n
      have fail : ¬jobRunning R v:=Nat.find_spec stopped
      have inOrder : ∀ i < n,jobRunning R (run R η s i) :=fun i hi=>not_not.mp (Nat.find_min stopped hi)
      have reason:=failed R v fail (diverges n)
      obtain ⟨t,_,_,hp',marks',⟨h,ih⟩,raw',bank',_,regs,_,_,_⟩:=simulate n false inOrder (by simp) (fun i _ z=>coins i z)
      let d:=bankRun L ω c t
      change d.cpu.pc=θ.entry at hp'
      have keep (i:ℕ) (low:2 ≤ i) (small:i < 16) : d.cpu.mem i=c.cpu.mem i:=regs i low (Or.inl small) (Or.inl (lt_of_lt_of_le (by omega) active.base))
      have inside:d.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c t).cpu.input.length + 1 < _;omega
      have cannotCoin:∀ z,R[v.pc]?=some (.coin z) → ω d.cpu.coinPos=η v.coinPos := by
        intro z h;rcases reason with h'|h' <;> rw [h'] at h <;> cases h
      obtain ⟨u,_,_,pc',_⟩:=(oneStep θ R).2 L active.link w ω η d v h active.base wide inside hp' ((keep 4 (by decide) (by decide)).trans one) ((keep 5 (by decide) (by decide)).trans zero) marks' ih bank' cannotCoin
      have trapExit:θ.exit v.input (VirtualStep.decode R[v.pc]?)=θ.stuck := by
        rcases reason with h'|h' <;> simp [h',VirtualStep.decode,JobLayout.exit]
      apply trapped L ω c θ.stuck (t+u) active.trap
      rw [runAdd];exact pc'.trans trapExit
    · intro t
      have inOrder : ∀ i < t,jobRunning R (run R η s i):=fun i _=>not_not.mp (fun h=>stopped ⟨i,h⟩)
      obtain ⟨u,lo,_,pc,_⟩:=simulate t false inOrder (by simp) (fun i _ z=>coins i z)
      change (bankRun L ω c u).cpu.pc=θ.entry at pc
      exact noEarly _ _ _ _ (notBlocked _ _ _ pc active.entry) _ lo
private theorem compiled (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ l i,i < (block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) :
    let label:=if live then Label.liveImage b else .jobImage b;let ret:=if live then Label.liveDone else .serve;
    LinkedJob R L (sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live) := by
  let label:=if live then Label.liveImage b else .jobImage b
  let ret:=if live then Label.liveDone else .serve
  let θ:=sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live
  change LinkedJob R L θ
  have actual:block R cap slice loc label=θ.code R:=by cases live <;> rfl
  have entry0:(θ.code R)[0]?=some (.core (.sub 19 21 4)) := by rfl
  have startL:L[θ.entry]?=some (.core (.sub 19 21 4)):=by
    have h:=atLabel label 0 (by rw [actual];exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_of_getElem? entry0)))
    change L[loc label+0]?=_ at h
    rw [Nat.add_zero,actual,entry0] at h;exact h
  have linkedImage : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]? := by
    intro i hi;have h:=atLabel label i (by rwa [actual]);change L[loc label+i]?=_ at h;rw [actual] at h;exact h
  have trap : L[loc .trap]?=some (.core (.jmp (loc .trap))):=atLabel .trap 0 (by change 0 < 1;decide)
  refine ⟨linkedImage,rfl,rfl,?_,?_,?_,trap⟩
  · change 22 ≤ 128+b.val*R.length;omega
  · intro j;rw [startL];intro h;cases h
  · intro j
    cases live with
    | true=>
      have h:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=atLabel .liveDone 0 (by change 0 < 3;decide)
      change L[loc .liveDone]?≠_;rw [h];intro bad;cases bad
    | false=>
      have h:L[loc .serve]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=atLabel .serve 0 (by change 0 < 7;decide)
      change L[loc .serve]?≠_;rw [h];intro bad;cases bad

theorem solution (linked : LinkedProgramSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let entry:=loc (if live then .liveImage b else .jobImage b);let done:=loc (if live then .liveDone else .serve);
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ),
      5 < 2^(w-1) → c.cpu.input.length+1 < 2^(w-1) → c.cpu.pc=entry → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
      SourcePCMarks c (sourceMarks R b) R.length s.pc → JobInput c s header → (∀ a,c.cells (b.val,a)=s.mem a) →
      (∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
      (∀ n, IsCompleted R (run R η s n) → (∀ i < n,¬IsCompleted R (run R η s i)) →
        let v:=run R η s n;
        ∃ t, n ≤ t ∧ t ≤ (n+1)*(R.length+25) ∧ let d:=bankRun L ω c t;
          d.cpu.pc=done ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output++(if live then v.output.drop s.output.length else []) ∧
          d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧ SourcePCMarks d (sourceMarks R b) R.length v.pc ∧
          (∀ a,d.cells (b.val,a)=v.mem a) ∧ (∀ b'≠b.val,∀ a,d.cells (b',a)=c.cells (b',a)) ∧
          (∀ (i : ℕ), 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < sourceMarks R b ∨ sourceMarks R b+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
          ∀ j ≤ t, ¬BankCompleted L (bankRun L ω c j) ∧ ∃ i ≤ n, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c b.val:ℕ∞)+usedCells (run R η s i)+1) ∧
      ((∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t)) := by
  dsimp only
  intro w ω η c s header hw raw hp h1 h0 marks inmap data coins
  exact casesOfRun oneStep jobs R _ _ (compiled R cap slice b live _ _ (linked R cap slice).2) w ω η c s header hw raw hp h1 h0 marks inmap data coins
