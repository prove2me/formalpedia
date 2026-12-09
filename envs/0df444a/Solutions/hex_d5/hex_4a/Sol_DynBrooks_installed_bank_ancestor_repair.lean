-- Prove2me | solution 1 for DynBrooks.installed_bank_ancestor_repair
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:19:03.873828+00:00
-- url     : https://prove2.me/submissions/766a6beb-7b46-45b8-a3b2-75597f054fca

import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2

private def loadWords (ps : List (ℕ×ℕ)) : Program := ps.flatMap fun p => packedLiteral p.1 p.2
private def loaded {w : ℕ} (a : ℕ) (ps : List (ℕ×ℕ)) (v : BitVec w) : BitVec w :=
  ps.foldl (fun z p => if a=p.1 then BitVec.ofNat w p.2 else z) v

private theorem loadEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (ps : List (ℕ×ℕ))
    (ok : ∀ q∈ps, q.1≠0) : ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (loadWords ps) → s.pc=e →
      ∀ a≠0, (run P ω s (loadWords ps).length).mem a=loaded a ps (s.mem a) := by
  induction ps with
  | nil => intro e s _ _ a _; rfl
  | cons p ps ih =>
    intro e s link pc a ha
    let x := packedLiteral p.1 p.2
    have split : loadWords (p::ps)=x++loadWords ps := rfl
    rw [split] at link ⊢
    let d := run P ω s x.length
    have head := leftCode link
    have mid := straight ω s head pc (literalWrites p.1 p.2) x.length le_rfl
    have word : d.mem a = if a=p.1 then BitVec.ofNat w p.2 else s.mem a := by
      by_cases h : a=p.1
      · subst a; rw [if_pos rfl]; exact literalWord P ω _ _ (ok p (by simp)) s head pc
      · simpa only [if_neg h] using mid.2.1 a (by simp [ha,h])
    rw [List.length_append,forward]
    have tail := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (e+x.length) d (rightCode link) mid.1 a ha
    exact tail.trans (congrArg (loaded a ps) word)

private theorem loadWrites (S : Finset ℕ) (ps : List (ℕ×ℕ)) (z : 0∈S) (ok : ∀ q∈ps,q.1∈S) :
    Writes S (loadWords ps) := by
  induction ps with
  | nil => exact writesZero
  | cons p ps ih =>
    apply writesAdd (writesLarger (literalWrites p.1 p.2) ?_) (ih (fun q h => ok q (List.mem_cons_of_mem p h)))
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · simpa only [h] using z
    · simpa only [Finset.mem_singleton.mp h] using ok p (by simp)

private def repairLiterals (R B b : ℕ) : List (ℕ×ℕ) :=
  [(8,2*sharedBankStride B),(12,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)),
   (16,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)),(24,2)]

private def endSetup : Program := [.one 4,.sub 26 4 4,.sub 14 26 4]
private def setupCode (R B b src : ℕ) : Program :=
  [wordCopy 2 src]++(loadWords (repairLiterals R B b)++endSetup)

private theorem preludeWrites (R B b src : ℕ) : Writes installedRepairTemps (setupCode R B b src) := by
  apply writesAdd (writesCons rfl (by decide) writesZero)
  apply writesAdd (loadWrites _ _ (by decide) ?_)
  · repeat first | exact writesZero | apply writesCons rfl (by decide)
  · intro p hp
    simp only [repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem preludeShape (R B b src e : ℕ) :
    (repair R B b src).emit e=setupCode R B b src++tournamentRepairBlock (e+(setupCode R B b src).length) := by
  simp only [repair,setupCode,repairLiterals,loadWords,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,
    RelocatableBankBlock.seq,RelocatableBankBlock.simple,RelocatableBankBlock.literal,RelocatableBankBlock.repairLoop,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,zero_add,endSetup]
  simp only [Nat.add_assoc]

private theorem preludeSize (R B b src : ℕ) : (repair R B b src).size=(setupCode R B b src).length+29 := by
  simpa only [preludeShape,List.length_append,show (tournamentRepairBlock (0+(setupCode R B b src).length)).length=29 from rfl]
    using ((repair R B b src).length 0).symm

private theorem endRun {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (link : PackedCodeAt P e endSetup) (pc : s.pc=e) :
    let d := run P ω s 3
    d.mem 4=1 ∧ d.mem 26=0 ∧ d.mem 14= ~~~(0 : BitVec w) ∧
    ∀ a, a≠4 → a≠26 → a≠14 → d.mem a=s.mem a := by
  have i0 : P[e]?=some (.one 4) := by simpa [endSetup] using link 0 (by decide)
  have i1 : P[e+1]?=some (.sub 26 4 4) := by simpa [endSetup] using link 1 (by decide)
  have i2 : P[e+2]?=some (.sub 14 26 4) := by simpa [endSetup] using link 2 (by decide)
  let d1 := s.assign 4 1
  let d2 := d1.assign 26 0
  let d3 := d2.assign 14 (~~~(0 : BitVec w))
  have s1 : run P ω s 1=d1 := by change step P ω s=_; simp only [step,pc,i0,d1]
  have s2 : run P ω s 2=d2 := by
    rw [next s 1,s1]; have pc1 : d1.pc=e+1 := by simp [d1,Config.assign,pc]
    simp [step,pc1,i1,d2]
  have s3 : run P ω s 3=d3 := by
    rw [next s 2,s2]; have pc2 : d2.pc=e+2 := by simp [d2,d1,Config.assign,pc,Nat.add_assoc]
    have minus : (0 : BitVec w)-1= ~~~(0: BitVec w) := by simp [BitVec.neg_one_eq_allOnes]
    simp only [step,pc2,i2]; change d2.assign 14 (d2.mem 26-d2.mem 4)=_
    have z : d2.mem 26=0 := by simp [d2,Config.assign]
    have one : d2.mem 4=1 := by simp [d2,d1,Config.assign]
    rw [z,one,minus]
  dsimp only; rw [s3]
  refine ⟨by simp [d3,d2,d1,Config.assign],by simp [d3,d2,Config.assign],by simp [d3,Config.assign],?_⟩
  intro a h4 h26 h14; simp [d3,d2,d1,Config.assign,h4,h26,h14]

private theorem setupRegs {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (R B b src i : ℕ) (pc : s.pc=e) (initial : s.mem src=BitVec.ofNat w i)
    (link : PackedCodeAt P e (setupCode R B b src)) :
    let d := run P ω s (setupCode R B b src).length
    d.mem 2=BitVec.ofNat w i ∧ d.mem 4=1 ∧ d.mem 8=BitVec.ofNat w (2*sharedBankStride B) ∧
    d.mem 12=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)) ∧
    d.mem 14= ~~~(0 : BitVec w) ∧ d.mem 16=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)) ∧
    d.mem 24=BitVec.ofNat w 2 ∧ d.mem 26=0 := by
  let ps := repairLiterals R B b
  let L := loadWords ps
  let s1 := run P ω s 1
  let s2 := run P ω s1 L.length
  have shape : setupCode R B b src=[wordCopy 2 src]++(L++endSetup) := rfl
  rw [shape] at link
  have rest : PackedCodeAt P (e+1) (L++endSetup) := rightCode link
  have first : P[s.pc]?=some (wordCopy 2 src) := by rw [pc]; simpa using leftCode link 0 (by simp)
  have c1 : s1=s.assign 2 (s.mem src) := by change step P ω s=_; simp [step,first,wordCopy]
  have pc1 : s1.pc=e+1 := by rw [c1]; simp [Config.assign,pc]
  have copy : s1.mem 2=BitVec.ofNat w i := by rw [c1]; simpa [Config.assign] using initial
  have ok : ∀ q∈ps, q.1≠0 := by
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have writes : Writes installedRepairTemps L := by
    apply loadWrites _ _ (by decide)
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have pc2 : s2.pc=e+1+L.length := (straight ω s1 (leftCode rest) pc1 writes L.length le_rfl).1
  have vals : ∀a≠0,s2.mem a=loaded a ps (s1.mem a) := loadEffect P ω ps ok (e+1) s1 (leftCode rest) pc1
  have last := endRun P ω s2 (rightCode rest) pc2
  have total : run P ω s (setupCode R B b src).length=run P ω s2 3 := by
    rw [shape,List.length_append,List.length_append,forward,forward]; rfl
  dsimp only; rw [total]
  obtain ⟨one,zero,neg,frame⟩ := last
  refine ⟨?_,one,?_,?_,neg,?_,?_,zero⟩
  all_goals rw [frame _ (by decide) (by decide) (by decide),vals _ (by decide)]
  all_goals simp [loaded,ps,repairLiterals,copy]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem high {a : ℕ} (h : 28≤a) : a∉installedRepairTemps := by
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem solution (hrepair : TournamentRepairRAMSpec) : InstalledBankRepairSpec := by
  intro R B b src hb P e w ω s n i keys cache
  dsimp only; intro hw hi fit pc index embedded kview cview
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let k := 4*b+2
  let c := sharedCacheField B b
  let K := packedPageField base stride 0 k
  let C := packedPageField base stride 0 c
  let X := setupCode R B b src
  let d := run P ω s X.length
  have shape := preludeShape R B b src e
  have size := preludeSize R B b src
  have installed : PackedCodeAt P e (X++tournamentRepairBlock (e+X.length)) := shape ▸ embedded
  have pre := leftCode installed
  have body : ∀j<29, P[e+X.length+j]?=(tournamentRepairBlock (e+X.length))[j]? := rightCode installed
  have setup := straight ω s pre pc (preludeWrites R B b src) X.length le_rfl
  have args := setupRegs P ω s R B b src i pc index pre
  obtain ⟨index',one,stepReg,kreg,ones,creg,two,zero⟩ := args
  have kk : k<stride := by dsimp [k,stride,sharedBankStride]; omega
  have cc : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have diff : k≠c := by dsimp [k,c,sharedCacheField]; omega
  have width : n<2^(w-1) := by
    apply lt_of_le_of_lt _ fit
    have := Nat.le_mul_of_pos_left (n+1) (show 0<sharedBankGuard R B+1 by omega)
    omega
  have kbig : 28≤K := by dsimp [K,base,sharedBankBase,packedPageField]; omega
  have cbig : 28≤C := by dsimp [C,base,sharedBankBase,packedPageField]; omega
  have kw : K+2*stride*n<2^w := by rw [coordinate]; exact fieldBound fit (by omega) kk
  have cw : C+2*stride*(2*n+1)<2^w := by rw [coordinate]; exact fieldBound fit le_rfl cc
  have separate (x y : ℕ) : K+2*stride*x≠C+2*stride*y := by
    rw [coordinate,coordinate]; exact disjointFields kk cc diff
  have keyIn (j : ℕ) (hj : 0<j) (hn : j≤n) :
      keys j<2^w ∧ cache j<2^w ∧ d.mem (K+2*stride*j)=BitVec.ofNat w (keys j) := by
    obtain ⟨a,bnd,v⟩ := kview j hj hn
    refine ⟨a,bnd,(setup.2.1 _ (high (by omega))).trans ?_⟩
    rw [coordinate]; exact v
  have cacheIn (j : ℕ) (hj : 0<j) : d.mem (C+2*stride*j)=tournamentCacheWord w n cache j := by
    rw [show d.mem (C+2*stride*j)=s.mem (C+2*stride*j) from setup.2.1 _ (high (by omega)),coordinate]
    exact cview j hj
  have result := hrepair P (e+X.length) body w ω d n i K C (2*stride) keys cache hw hi width
    (by dsimp [stride,sharedBankStride]; omega) kbig cbig kw cw separate setup.1 index' one stepReg kreg ones creg two zero
    keyIn cacheIn
  obtain ⟨exitPC,_,fields,frame,inside,_⟩ := result
  let L := 29*(tournamentPath i).length+2
  have lengthEq : (repair R B b src).size-29+29*(tournamentPath i).length+2=X.length+L := by
    dsimp [X,L]; omega
  rw [lengthEq]
  rw [forward]
  refine ⟨?_,?_,?_,?_⟩
  · have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
    exact exitPC.trans eq
  · intro j hj
    simpa only [C,c,base,stride,coordinate] using fields j hj
  · intro a ha off
    have sub : repairTemps ⊆ installedRepairTemps := by decide
    have short : a∉repairTemps := fun h => ha (sub h)
    exact (frame a short (fun j hj => by simpa only [C,c,base,stride,coordinate] using off j hj)).trans
      (setup.2.1 a ha)
  · intro u hu
    by_cases h : u<X.length
    · have hpc := (straight ω s pre pc (preludeWrites R B b src) u (by omega)).1
      rw [hpc]; dsimp [X] at h; omega
    · let j := u-X.length
      have split : u=X.length+j := by dsimp [j]; omega
      have lim : j<L := by omega
      rw [split,forward]
      obtain ⟨lo,up⟩ := inside j lim
      change e≤(run P ω d j).pc ∧ (run P ω d j).pc<e+(repair R B b src).size
      refine ⟨(Nat.le_add_right e X.length).trans lo,?_⟩
      have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
      simpa only [←eq] using up
