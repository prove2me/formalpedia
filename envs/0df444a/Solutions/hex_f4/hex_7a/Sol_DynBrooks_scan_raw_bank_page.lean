-- Prove2me | solution 1 for DynBrooks.scan_raw_bank_page
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:54:24.368025+00:00
-- url     : https://prove2.me/submissions/604c2859-5fc1-45a1-ac68-4f8c072d258e

import Definitions.hex_61.hex_b4.Def_DynBrooks_RawBankPageScan

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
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

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private def temp : Finset ℕ := {0,2,4,12,14,16}

private theorem pairWrites : Writes temp bankPageScanPair := by
  repeat first | exact writesZero | apply writesCons rfl (by simp [temp])

private theorem setupWrites : Writes temp bankPageScanSetup := by
  repeat first | exact writesZero | apply writesCons rfl (by simp [temp])

private theorem rowsWrites (n : ℕ) : Writes temp (bankPageScanRows n) := by
  induction n with | zero => exact writesZero | succ n ih => exact writesAdd ih pairWrites

private theorem rowsLen (n : ℕ) : (bankPageScanRows n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bankPageScanRows,List.length_append,ih,show bankPageScanPair.length=6 from rfl]; omega

private theorem space {w} {s d : Config w} (frame : ∀ a∉temp,d.mem a=s.mem a) : usedCells d≤usedCells s+6 := by
  let S := {i : ℕ | s.mem i≠0}
  have sub : {i : ℕ | d.mem i≠0} ⊆ S∪(temp : Set ℕ) := by
    intro i hi; by_cases h : i∈temp
    · exact Or.inr h
    · exact Or.inl (by simpa only [S,Set.mem_ofPred_eq,frame _ h] using hi)
  have card : temp.card=6 := by decide
  simpa only [usedCells,S,Set.encard_coe_eq_coe_finsetCard,card,Nat.cast_ofNat] using (Set.encard_mono sub).trans (Set.encard_union_le S temp)

private theorem keyOdd (k : ℕ) : directorySlot k%2=1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr; simp [directorySlot]
private theorem keyHalf (k : ℕ) : directorySlot k/2=k/2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem pairRun {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (entry a : ℕ)
    (pc : s.pc=entry) (link : PackedCodeAt P entry bankPageScanPair) (lo : 28≤a) (cap : a+8<2^w)
    (v : s.mem 4=BitVec.ofNat w a) (two : s.mem 14=BitVec.ofNat w 2) (six : s.mem 16=BitVec.ofNat w 6) :
    let d := run P ω s 6
    d.mem 4=BitVec.ofNat w (a+8) ∧ d.mem 12=(s.mem 12 ||| s.mem a) ||| s.mem (a+2) := by
  let x := s.mem a
  let y := s.mem (a+2)
  let acc := s.mem 12
  have at0 : (s.mem 4).toNat=a := by rw [v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have at2 : (BitVec.ofNat w (a+2)).toNat=a+2 := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let s1 := s.assign 2 x
  let s2 := s1.assign 12 (acc|||x)
  let s3 := s2.assign 4 (BitVec.ofNat w (a+2))
  let s4 := s3.assign 2 y
  let s5 := s4.assign 12 ((acc|||x)|||y)
  let s6 := s5.assign 4 (BitVec.ofNat w (a+8))
  have i0 : P[entry]?=some (.load 2 4) := by simpa [bankPageScanPair] using link 0 (by decide)
  have i1 : P[entry+1]?=some (.bor 12 12 2) := by simpa [bankPageScanPair] using link 1 (by decide)
  have i2 : P[entry+2]?=some (.add 4 4 14) := by simpa [bankPageScanPair] using link 2 (by decide)
  have i3 : P[entry+3]?=some (.load 2 4) := by simpa [bankPageScanPair] using link 3 (by decide)
  have i4 : P[entry+4]?=some (.bor 12 12 2) := by simpa [bankPageScanPair] using link 4 (by decide)
  have i5 : P[entry+5]?=some (.add 4 4 16) := by simpa [bankPageScanPair] using link 5 (by decide)
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,at0,s1,x]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have hpc : s1.pc=entry+1 := (straight ω s link pc pairWrites 1 (by decide)).1 |> fun h => r1 ▸ h
    simp only [step,hpc,i1]
    simp [s2,s1,Config.assign,x,acc]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have hpc : s2.pc=entry+2 := (straight ω s link pc pairWrites 2 (by decide)).1 |> fun h => r2 ▸ h
    simp only [step,hpc,i2]
    simp [s3,s2,s1,Config.assign,v,two,BitVec.ofNat_add_ofNat,x,acc]
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have hpc : s3.pc=entry+3 := (straight ω s link pc pairWrites 3 (by decide)).1 |> fun h => r3 ▸ h
    simp only [step,hpc,i3]
    simp [s4,s3,s2,s1,Config.assign,at2,Function.update_of_ne (show a+2≠4 by omega),Function.update_of_ne (show a+2≠12 by omega),Function.update_of_ne (show a+2≠2 by omega),x,y,acc]
  have r5 : run P ω s 5=s5 := by
    rw [next s 4,r4]
    have hpc : s4.pc=entry+4 := (straight ω s link pc pairWrites 4 (by decide)).1 |> fun h => r4 ▸ h
    simp only [step,hpc,i4]
    simp [s5,s4,s3,s2,s1,Config.assign,x,y,acc]
  have r6 : run P ω s 6=s6 := by
    rw [next s 5,r5]
    have hpc : s5.pc=entry+5 := (straight ω s link pc pairWrites 5 (by decide)).1 |> fun h => r5 ▸ h
    simp only [step,hpc,i5]
    simp [s6,s5,s4,s3,s2,s1,Config.assign,six,BitVec.ofNat_add_ofNat,show a+2+6=a+8 by omega,x,y,acc]
  rw [r6]; simp [s6,s5,Config.assign,acc,x,y]

private theorem scanWritesSmall (n : ℕ) : Writes {2,4,12} (bankPageScanRows n) := by
  induction n with
  | zero => exact writesZero
  | succ k prev => apply writesAdd prev; repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem scanRows {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (entry a : ℕ) (pc : s.pc=entry)
    (lo : 28≤a) (v : s.mem 4=BitVec.ofNat w a) (initial : s.mem 12=0)
    (two : s.mem 14=BitVec.ofNat w 2) (six : s.mem 16=BitVec.ofNat w 6) : ∀ n : ℕ,
    PackedCodeAt P entry (bankPageScanRows n) → a+8*n<2^w →
    let d := run P ω s (6*n)
    d.mem 4=BitVec.ofNat w (a+8*n) ∧
      (d.mem 12=0 ↔ ∀ b<n, s.mem (a+8*b)=0 ∧ s.mem (a+8*b+2)=0) := by
  intro n
  induction n with
  | zero => intro _ _; simpa [run,initial] using v
  | succ n ih =>
    intro link cap
    let d := run P ω s (6*n)
    have split : PackedCodeAt P entry (bankPageScanRows n++bankPageScanPair) := link
    obtain ⟨index,acc⟩ := ih (leftCode split) (by omega)
    have straightN := straight ω s (leftCode split) pc (rowsWrites n) (6*n) (by rw [rowsLen])
    have pos : d.pc=entry+(bankPageScanRows n).length := by simpa only [rowsLen] using straightN.1
    have noLoad (x : ℕ) (h : 28≤x) : d.mem x=s.mem x := straightN.2.1 _ (by simp only [temp,Finset.mem_insert,Finset.mem_singleton]; omega)
    have twoN : d.mem 14=BitVec.ofNat w 2 := by
      exact ((straight ω s (leftCode split) pc (scanWritesSmall n) (6*n) (by rw [rowsLen])).2.1 _ (by simp)).trans two
    have sixN : d.mem 16=BitVec.ofNat w 6 := by
      exact ((straight ω s (leftCode split) pc (scanWritesSmall n) (6*n) (by rw [rowsLen])).2.1 _ (by simp)).trans six
    have equalAddress : a+8*(n+1)=a+8*n+8 := by omega
    obtain ⟨ptr,union⟩ := pairRun P ω d _ (a+8*n) pos (rightCode split) (by omega) (by omega) index twoN sixN
    dsimp only
    rw [show 6*(n+1)=6*n+6 by omega,forward,equalAddress]
    refine ⟨ptr,?_⟩
    change (run P ω d 6).mem 12=0 ↔ _
    have bitOr (x y : BitVec w) : x ||| y=0 ↔ x=0 ∧ y=0 := BitVec.or_eq_zero_iff
    rw [union,bitOr,bitOr,noLoad (a+8*n) (by omega),noLoad (a+8*n+2) (by omega),acc]
    constructor
    · rintro ⟨⟨before,even⟩,odd⟩ b hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with smaller|rfl
      · exact before b smaller
      · exact ⟨even,odd⟩
    · intro all
      exact ⟨⟨fun b hb => all b (by omega),(all n (by omega)).1⟩,(all n (by omega)).2⟩

private theorem setupRun {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (entry base : ℕ)
    (link : PackedCodeAt P entry bankPageScanSetup) (pc : s.pc=entry) (hw : 0<w) (lane : (s.mem 8).toNat=2*base) :
    let q := directorySlot (s.mem 6).toNat
    let a := (s.mem q).toNat+2*base
    let d := run P ω s 8
    d.mem 4=BitVec.ofNat w a ∧ d.mem 12=0 ∧ d.mem 14=BitVec.ofNat w 2 ∧ d.mem 16=BitVec.ofNat w 6 := by
  let q := directorySlot (s.mem 6).toNat
  let a := (s.mem q).toNat+2*base
  let z := s.mem 6 ||| 1
  have atQ : z.toNat=q := by simp [z,q,directorySlot,BitVec.toNat_one hw]
  have oo := keyOdd (s.mem 6).toNat
  change q%2=1 at oo
  have address : s.mem q+s.mem 8=BitVec.ofNat w a := by
    change _=BitVec.ofNat w ((s.mem q).toNat+2*base)
    rw [←lane,←BitVec.ofNat_add_ofNat]; simp
  have u2 : (1 : BitVec w)+1=BitVec.ofNat w 2 := BitVec.ofNat_add_ofNat 1 1
  have u4 : BitVec.ofNat w 2+BitVec.ofNat w 2=BitVec.ofNat w 4 := BitVec.ofNat_add_ofNat 2 2
  have u6 : BitVec.ofNat w 4+BitVec.ofNat w 2=BitVec.ofNat w 6 := BitVec.ofNat_add_ofNat 4 2
  have i0 : P[entry]?=some (.one 0) := by simpa [bankPageScanSetup] using link 0 (by decide)
  have i1 : P[entry+1]?=some (.bor 2 6 0) := by simpa [bankPageScanSetup] using link 1 (by decide)
  have i2 : P[entry+2]?=some (.load 4 2) := by simpa [bankPageScanSetup] using link 2 (by decide)
  have i3 : P[entry+3]?=some (.add 4 4 8) := by simpa [bankPageScanSetup] using link 3 (by decide)
  have i4 : P[entry+4]?=some (.sub 12 0 0) := by simpa [bankPageScanSetup] using link 4 (by decide)
  have i5 : P[entry+5]?=some (.add 14 0 0) := by simpa [bankPageScanSetup] using link 5 (by decide)
  have i6 : P[entry+6]?=some (.add 16 14 14) := by simpa [bankPageScanSetup] using link 6 (by decide)
  have i7 : P[entry+7]?=some (.add 16 16 14) := by simpa [bankPageScanSetup] using link 7 (by decide)
  let s1 := s.assign 0 (1)
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,s1]
  let s2 := s1.assign 2 (z)
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have hpc : s1.pc=entry+1 := r1 ▸ (straight ω s link pc setupWrites 1 (by decide)).1
    simp only [step,hpc,i1]
    simp [s2,s1,Config.assign,z]
  let s3 := s2.assign 4 (s.mem q)
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have hpc : s2.pc=entry+2 := r2 ▸ (straight ω s link pc setupWrites 2 (by decide)).1
    simp only [step,hpc,i2]
    simp [s3,s2,s1,Config.assign,atQ,Function.update_of_ne (show q≠2 by omega),Function.update_of_ne (show q≠0 by omega)]
  let s4 := s3.assign 4 (BitVec.ofNat w a)
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have hpc : s3.pc=entry+3 := r3 ▸ (straight ω s link pc setupWrites 3 (by decide)).1
    simp only [step,hpc,i3]
    simp [s4,s3,s2,s1,Config.assign,address]
  let s5 := s4.assign 12 (0)
  have r5 : run P ω s 5=s5 := by
    rw [next s 4,r4]
    have hpc : s4.pc=entry+4 := r4 ▸ (straight ω s link pc setupWrites 4 (by decide)).1
    simp only [step,hpc,i4]
    simp [s5,s4,s3,s2,s1,Config.assign]
  let s6 := s5.assign 14 (BitVec.ofNat w 2)
  have r6 : run P ω s 6=s6 := by
    rw [next s 5,r5]
    have hpc : s5.pc=entry+5 := r5 ▸ (straight ω s link pc setupWrites 5 (by decide)).1
    simp only [step,hpc,i5]
    have k : s5.mem 0=1 := by simp [s5,s4,s3,s2,s1,Config.assign]
    simp only [s6,k,u2]
  let s7 := s6.assign 16 (BitVec.ofNat w 4)
  have r7 : run P ω s 7=s7 := by
    rw [next s 6,r6]
    have hpc : s6.pc=entry+6 := r6 ▸ (straight ω s link pc setupWrites 6 (by decide)).1
    simp only [step,hpc,i6]
    simp [s7,s6,s5,s4,s3,s2,s1,Config.assign,u4]
  let s8 := s7.assign 16 (BitVec.ofNat w 6)
  have r8 : run P ω s 8=s8 := by
    rw [next s 7,r7]
    have hpc : s7.pc=entry+7 := r7 ▸ (straight ω s link pc setupWrites 7 (by decide)).1
    simp only [step,hpc,i7]
    simp [s8,s7,s6,s5,s4,s3,s2,s1,Config.assign,u6]
  rw [r8]; simp [s8,s7,s6,s5,s4,Config.assign,a,q]

theorem solution : RawBankPageScanSpec := by
  intro P entry B link w base ω s cells hw baseHigh pc lane view
  let q := directorySlot (s.mem 6).toNat
  let even := 2*(q/2)
  let a := (s.mem q).toNat+2*base
  dsimp only; intro cap
  change a+8*B<2^w at cap
  have low : 28≤a := by dsimp [a]; omega
  let c := run P ω s 8
  let d := run P ω s (8+6*B)
  have split : PackedCodeAt P entry (bankPageScanSetup++bankPageScanRows B) := link
  have writes : Writes temp (bankPageScanBlock B) := writesAdd setupWrites (rowsWrites B)
  have len : (bankPageScanBlock B).length=8+6*B := by simp only [bankPageScanBlock,List.length_append,rowsLen,show bankPageScanSetup.length=8 from rfl]
  have sc := straight ω s (leftCode split) pc setupWrites 8 (by decide)
  obtain ⟨ptr,ini,two,six⟩ := setupRun P ω s entry base (leftCode split) pc hw lane
  have info := scanRows P ω c (entry+8) a sc.1 low ptr ini two six B (rightCode split) cap
  have endRun : d=run P ω c (6*B) := forward s 8 (6*B)
  have odd := keyOdd (s.mem 6).toNat
  change q%2=1 at odd
  have qbound : q<2^w := by
    have nat : (s.mem 6 ||| (1 : BitVec w)).toNat=q := by simp [q,directorySlot,BitVec.toNat_one hw]
    rw [←nat]; exact (s.mem 6 ||| (1 : BitVec w)).toNat_lt_twoPow_of_le le_rfl
  have pair : q=even+1 := by dsimp [even]; omega
  have same (i : ℕ) (h : i/2=q/2) : directorySlot i=q := by have := keyOdd i; have := keyHalf i; omega
  have eSlot : directorySlot even=q := same _ (by dsimp [even]; omega)
  have oSlot : directorySlot (even+1)=q := same _ (by dsimp [even]; omega)
  have payload (b : ℕ) (hb : b<B) : c.mem (a+8*b)=cells (b,even) ∧ c.mem (a+8*b+2)=cells (b,even+1) := by
    have h0 := (view b hb even (by omega)).2
    have h1 := (view b hb (even+1) (by omega)).2
    have addr0 : payloadAddress s.mem base b even=a+8*b := by
      simp only [payloadAddress,eSlot,payloadLane,show even%2=0 by dsimp [even]; omega,mul_zero,Nat.add_zero,a]; ring
    have addr1 : payloadAddress s.mem base b (even+1)=a+8*b+2 := by
      simp only [payloadAddress,oSlot,payloadLane,show (even+1)%2=1 by dsimp [even]; omega,mul_one,a]; ring
    have unmod (x : ℕ) (hx : 28≤x) : c.mem x=s.mem x := sc.2.1 _ (by simp only [temp,Finset.mem_insert,Finset.mem_singleton]; omega)
    rw [addr0] at h0; rw [addr1] at h1
    exact ⟨(unmod _ (by omega)).trans h0,(unmod _ (by omega)).trans h1⟩
  have allZero : d.mem 12=0 ↔ ∀ b<B,cells (b,even)=0 ∧ cells (b,even+1)=0 := by
    rw [endRun,info.2]
    constructor
    · intro un b hb; simpa only [(payload b hb).1,(payload b hb).2] using un b hb
    · intro un b hb; simpa only [(payload b hb).1,(payload b hb).2] using un b hb
  have used : bankPageOccupied B cells q=true ↔ ∃ b<B,cells (b,even)≠0 ∨ cells (b,even+1)≠0 := by
    simp only [bankPageOccupied,List.any_eq_true,List.mem_range,decide_eq_true_eq,even]
  refine ⟨?_,?_,?_,?_⟩
  · change d.mem 12≠0 ↔ bankPageOccupied B cells q=true
    rw [used]
    constructor
    · intro non
      by_contra absent
      apply non; apply allZero.mpr
      intro b hb
      have neither : ¬(cells (b,even)≠0 ∨ cells (b,even+1)≠0) := fun h => absent ⟨b,hb,h⟩
      tauto
    · rintro ⟨b,hb,old⟩ zero
      obtain ⟨x,y⟩ := allZero.mp zero b hb
      exact old.elim (fun h => h x) (fun h => h y)
  · change (d.mem 4).toNat=a+8*B
    rw [endRun,info.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  · intro j hj; exact simpleReadNever ω s link pc writes j (by rw [len]; exact hj)
  · intro j hj
    obtain ⟨jp,fr,i,o,c⟩ := straight ω s link pc writes j (by rw [len]; exact hj)
    refine ⟨jp,i,o,c,?_,space fr⟩
    intro z h0 h2 h4 h12 h14 h16
    exact fr z (by simp only [temp,Finset.mem_insert,Finset.mem_singleton]; tauto)
