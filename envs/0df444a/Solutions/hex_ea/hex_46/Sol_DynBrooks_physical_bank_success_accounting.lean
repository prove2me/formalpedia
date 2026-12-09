-- Prove2me | solution 1 for DynBrooks.physical_bank_success_accounting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:14:51.21462+00:00
-- url     : https://prove2.me/submissions/d53f2bc6-2f8e-4eb7-b6b5-c7b28bfdc573

import Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def silent : Instr → Bool
  | .read .. | .write .. | .coin .. => false
  | _ => true

private def Quiet (x : RelocatableBankBlock) : Prop := ∀ e, (x.emit e).all silent=true

private theorem quietSimple (X : Program) (h : X.all silent=true) : Quiet (RelocatableBankBlock.simple X) := fun _ => h

private theorem quietSequence {x y : RelocatableBankBlock} (a : Quiet x) (b : Quiet y) : Quiet (x.seq y) := by
  intro e; simp only [RelocatableBankBlock.seq,List.all_append,a e,b (e+x.size),Bool.and_self]

private theorem quietChain (xs : List RelocatableBankBlock) (h : ∀ x∈xs, Quiet x) : Quiet (RelocatableBankBlock.chain xs) := by
  induction xs with
  | nil => exact quietSimple [] rfl
  | cons x xs ih => exact quietSequence (h _ (by simp)) (ih (by intro a ha; exact h _ (by simp [ha])))

private theorem quietNegative (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.neg r yes no) := by
  intro e; simp [RelocatableBankBlock.neg,silent,a _,b _]

private theorem quietZero (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.zero r yes no) :=
  quietSequence (quietSimple _ rfl) (quietNegative _ a b)

private theorem quietAll (B : ℕ) (f : ℕ → RelocatableBankBlock) (h : ∀ b, Quiet (f b)) : Quiet (RelocatableBankBlock.allBanks B f) := by
  apply quietChain; intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact h b

private theorem digitsSilent (r n : ℕ) : (packedLiteralDigits r n).all silent=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]; split
    · rfl
    · rw [List.all_append,ih (n/2) (by omega)]
      split <;> rfl

private theorem quietLiteral (r n : ℕ) : Quiet (RelocatableBankBlock.literal r n) := by
  apply quietSimple
  simp [packedLiteral,silent,digitsSilent]

private theorem quietRepairLoop : Quiet RelocatableBankBlock.repairLoop := fun _ => rfl
private theorem scanSilent (B : ℕ) : (bankPageScanBlock B).all silent=true := by
  have loop (n : ℕ) : (bankPageScanRows n).all silent=true := by
    induction n with | zero => rfl | succ n ih => simp only [bankPageScanRows,List.all_append,ih]; rfl
  simp only [bankPageScanBlock,List.all_append,loop]; rfl
private theorem moveSilent (m : ℕ) : (relocatePageBlock m).all silent=true := by
  induction m with | zero => rfl | succ n ih => simp only [relocatePageBlock,List.all_append,ih]; rfl

private theorem guardQuiet (R B : ℕ) : Quiet (PhysicalBankChanges.guard R B) := by
  unfold PhysicalBankChanges.guard; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietNegative 4 (quietSimple _ rfl) (quietSimple _ rfl), by simp⟩

private theorem idQuiet (R B : ℕ) : Quiet (identify R B) := by
  unfold identify; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, by simp⟩

private theorem counterQuiet (R b : ℕ) (d : Bool) : Quiet (counterUpdate R b d) := by cases d <;> exact quietSimple _ rfl

private theorem payloadQuiet (R B b : ℕ) : Quiet (payloadUpdate R B b) := by
  unfold payloadUpdate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietSimple _ rfl, by simp⟩

private theorem repairQuiet (R B b row : ℕ) : Quiet (repair R B b row) := by
  unfold repair; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietSimple _ rfl, quietRepairLoop, by simp⟩

private theorem allRepairQuiet (R B row : ℕ) : Quiet (repairAll R B row) := quietAll _ _ (fun b => repairQuiet R B b row)

private theorem allocQuiet (R B : ℕ) : Quiet (allocate R B) := by
  unfold allocate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem clearQuiet (R B : ℕ) : Quiet (clearLastCaches R B) := by
  unfold clearLastCaches; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem compactQuiet (R B : ℕ) : Quiet (compact R B) := by
  unfold compact; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietSimple _ (moveSilent _), by simp⟩

private theorem retireQuiet (R B b : ℕ) : Quiet (retire R B b) := by
  have c := clearQuiet R B; have p := repairQuiet R B b (row R B); have compact := compactQuiet R B
  have pa := allRepairQuiet R B (parent R B); have ro := allRepairQuiet R B (row R B)
  unfold retire; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨p,quietSimple _ rfl,quietLiteral _ _,quietSimple _ rfl,c,pa,compact,quietSimple _ rfl,
    quietNegative _ (quietSimple _ rfl) ro,by simp⟩

private theorem insertQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.insert R B b) := by
  have g := guardQuiet R B; have i := idQuiet R B; have c := counterQuiet R b true; have a := allocQuiet R B
  have p := payloadQuiet R B b; have all := allRepairQuiet R B (row R B); have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.insert; apply quietChain
  simp only [List.forall_mem_cons]
  refine ⟨g,i,c,quietZero _ ?_ (quietSequence p r),by simp⟩
  apply quietChain; simp only [List.forall_mem_cons]; exact ⟨a,p,all,by simp⟩

private theorem eraseQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.erase R B b) := by
  have i := idQuiet R B; have c := counterQuiet R b false; have p := payloadQuiet R B b
  have a := retireQuiet R B b; have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.erase; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨i,c,p,quietLiteral _ _,quietSimple _ (scanSilent B),quietZero _ a r,by simp⟩

private theorem codeSilent (R B : ℕ) (d : Bool) (b e done : ℕ) : (code R B d b e done).all silent=true := by
  have last : Quiet (finish R B done) := quietSimple _ rfl
  cases d
  · exact quietSequence (eraseQuiet R B b) last e
  · exact quietSequence (insertQuiet R B b) last e

private theorem used_assign {w} (s : Config w) (i : ℕ) (v : BitVec w) : usedCells (s.assign i v) ≤ usedCells s+1 := by
  let S := {j : ℕ | s.mem j ≠ 0}
  have sub : {j : ℕ | (s.assign i v).mem j ≠ 0} ⊆ insert i S := by
    intro j hj; by_cases h : j=i
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hj)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem clockStep {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (op : Instr)
    (ip : P[s.pc]?=some op) (h : silent op=true) :
    let d := step P ω s
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+1 := by
  cases op <;> simp only [silent] at h <;> try contradiction
  all_goals simp only [step,ip]
  all_goals first
    | exact ⟨rfl,rfl,rfl,used_assign _ _ _⟩
    | exact ⟨True.intro,True.intro,True.intro,by change usedCells s≤usedCells s+1; simp⟩
    | split <;> exact ⟨rfl,rfl,rfl,by change usedCells s≤usedCells s+1; simp⟩

private theorem trace {w} (P L : Program) (e t : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (code : PackedCodeAt P e L) (free : L.all silent=true)
    (range : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+L.length) :
    (∀u<t,¬IsCompleted P (run P ω s u)) ∧ ∀ u≤t, let d := run P ω s u
      d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+(u:ℕ∞) := by
  have atOp (u : ℕ) (hu : u<t) : ∃ op, P[(run P ω s u).pc]?=some op ∧ silent op=true := by
    obtain ⟨lo,hi⟩ := range u hu
    let i := (run P ω s u).pc-e
    have bound : i<L.length := by dsimp [i]; omega
    have jump : (run P ω s u).pc=e+i := by dsimp [i]; omega
    refine ⟨L[i],?_,List.all_eq_true.mp free _ (List.getElem_mem bound)⟩
    rw [jump,code i bound,List.getElem?_eq_getElem bound]
  constructor
  · intro u hu; obtain ⟨op,ip,ok⟩ := atOp u hu
    rintro ⟨⟨a,lookup⟩,_⟩; rw [ip] at lookup
    obtain rfl := Option.some.inj lookup
    cases ok
  · intro u
    induction u with
    | zero => intro _; exact ⟨rfl,rfl,rfl,by simp [run]⟩
    | succ u ih =>
      intro limit
      obtain ⟨ip,op,co,sp⟩ := ih (by omega)
      obtain ⟨ins,l,q⟩ := atOp u (by omega)
      obtain ⟨jump,out,coins,delta⟩ := clockStep P ω (run P ω s u) ins l q
      rw [show run P ω s (u+1)=step P ω (run P ω s u) from Function.iterate_succ_apply' _ _ _]
      refine ⟨jump.trans ip,out.trans op,coins.trans co,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using delta.trans (add_le_add sp (le_refl (1:ℕ∞)))

private theorem spaceLift {x y : ℕ∞} {a : ℝ} (t : ℕ) (h : LeReal x a) (le : y≤x+t) : LeReal y (a+t) := by
  obtain ⟨n,hn,na⟩ := h
  have yn : y≤((n+t:ℕ):ℕ∞) := by simpa only [hn,Nat.cast_add] using le
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) yn
  have cmp : y≤n+t := by exact_mod_cast yn
  have real : (y:ℝ)≤(n:ℝ)+t := by exact_mod_cast cmp
  exact ⟨y,rfl,by linarith⟩

private theorem leReal_mono {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (le : a≤b) : LeReal x b := by
  obtain ⟨n,eq,lt⟩ := h; exact ⟨n,eq,lt.trans le⟩

private def arena (R B : ℕ) : ℝ := ((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)
private theorem constantBounds (R B : ℕ) : arena R B+2*timeFactor R B≤factor R B := by
  let x := span R B+sharedBankBase R B+sharedBankStride B+10
  have term : (B+1)*(span R B+1)≤(B+1)*x := Nat.mul_le_mul_left _ (by dsimp [x]; omega)
  have area : sharedBankBase R B+sharedBankStride B+1≤(B+1)*x := by
    have lt : sharedBankBase R B+sharedBankStride B+1≤x := by dsimp [x]; omega
    exact lt.trans (Nat.le_mul_of_pos_left x (by omega))
  unfold arena timeFactor factor
  push_cast
  have nm : sharedBankBase R B+sharedBankStride B+1 + 2*(10*(B+1)*(span R B+1))≤100*(B+1)*x := by
    rw [Nat.mul_assoc 10, Nat.mul_assoc 100]; omega
  exact_mod_cast nm

private theorem release {R B w} (storage : SharedBankStorageSpec) (dir : Bool) (b e done : ℕ) (P : Program) (ω : ℕ → BitVec w)
    (s : Config w) (cells after : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (codeAt : PackedCodeAt P e (code R B dir b e done)) (t : ℕ) (ht : 0<t) (pc : (run P ω s t).pc=done)
    (finish : Nonempty (SharedBankStorage R B w after (run P ω s t).mem))
    (reg : ∀i<R,(run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i))
    (ranges : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B dir b e done).length)
    (cost : (t:ℝ)≤timeFactor R B*((Nat.clog 2 (max cells.support.card after.support.card+2):ℝ)+1)) :
    bankWriteResult R B (factor R B) P ω s done cells after := by
  let m := max cells.support.card after.support.card
  let log := Nat.clog 2 (m+2)
  let A := arena R B; let H := timeFactor R B; let F := factor R B
  have hA : 0≤A := by dsimp [A,arena]; positivity
  have hH : 0≤H := by dsimp [H,timeFactor]; positivity
  have bound : A+2*H≤F := constantBounds _ _
  have stateBound : LeReal (usedCells s) (A*(1+cells.support.card)) := (storage.2.2 R B w ⟨s,cells⟩ s st).2.1
  have linLog : log ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m+1))
  have logReal : (log:ℝ)+1≤2*(1+(m:ℝ)) := by
    have h : (log:ℝ)≤(m:ℝ)+1 := by exact_mod_cast linLog
    have := Nat.cast_nonneg (α:=ℝ) m; linarith
  have cost' : (t:ℝ) ≤ H*((log:ℝ)+1) := cost
  obtain ⟨safe,all⟩ := trace P _ e t ω s codeAt (codeSilent _ _ _ _ _ _) ranges
  obtain ⟨input,out,coins,_⟩ := all t le_rfl
  refine Or.inr ⟨t,ht,pc,finish,reg,input,out,coins,safe,?_⟩
  intro _
  constructor
  · change (t:ℝ)≤F*((log:ℝ)+1)^2
    have lp := Nat.cast_nonneg (α:=ℝ) log
    have lc : (log:ℝ)+1≤((log:ℝ)+1)^2 := by nlinarith [sq_nonneg (log:ℝ)]
    exact cost'.trans (mul_le_mul (by linarith) lc (by positivity) (by linarith))
  · intro u hu
    obtain ⟨_,_,_,sup⟩ := all u hu
    apply leReal_mono (spaceLift u stateBound sup)
    have us : (u:ℝ)≤t := by exact_mod_cast hu
    have zc : (cells.support.card:ℝ) ≤ m := by exact_mod_cast le_max_left cells.support.card after.support.card
    change A*(1+cells.support.card)+u≤F*(1+(m:ℝ))
    calc
      _ ≤ A*(1+(m:ℝ)) + H*(2*(1+(m:ℝ))) := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
        (us.trans (cost'.trans (mul_le_mul_of_nonneg_left logReal hH)))
      _ = (A+2*H)*(1+(m:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

theorem solution (hguard : InstalledBankGuardSpec) (hstorage : SharedBankStorageSpec)
    (R B : ℕ) (grow : Bool) (cert : Successful R B grow) : Executes R B grow := by
  intro b hb P e done w ω s cells hw pc st link lane
  dsimp only; intro val mode
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let newCells := cells.update (b,k) v
  by_cases cap : bankFits (sharedBankGuard R B) w newCells.support.card
  · obtain ⟨t,pos,endPC,final,regs,safe,cost⟩ := cert b hb P e done w ω s cells hw pc st link lane val mode cap
    exact release hstorage grow b e done P ω s cells _ st link t pos endPC final regs safe cost
  · cases grow
    · have value : v=0 := mode.2
      have card : newCells.support.card≤cells.support.card := by
        change (cells.update (b,k) v).support.card≤cells.support.card
        rw [value,Finsupp.support_update_zero]; exact Finset.card_le_card (Finset.erase_subset _ _)
      have was := st.capacity
      unfold bankFits at was cap
      have le := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show newCells.support.card+1≤cells.support.card+1 by omega)
      omega
    · exact (hguard.2 R B b e done w P ω s cells st hw pc link mode.1 mode.2 cap).2
