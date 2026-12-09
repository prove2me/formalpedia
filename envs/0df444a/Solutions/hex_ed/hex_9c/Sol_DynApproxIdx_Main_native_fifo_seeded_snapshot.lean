-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_seeded_snapshot
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:23:23.34033+00:00
-- url     : https://prove2.me/submissions/62504dda-6c22-4495-8f22-dc0e3e4c1836

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def put {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) : Config w :=
  {c.assign i v with pc:=loc}
private def go {w : ℕ} (c : Config w) (loc : ℕ) : Config w := {c with pc:=loc}
@[simp] private theorem readPut {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).mem a = if a=i then v else c.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]
@[simp] private theorem readGo {w : ℕ} (c : Config w) (loc a : ℕ) : (go c loc).mem a=c.mem a := rfl
private theorem next {w t : ℕ} {P : Program} {η : ℕ → BitVec w} {c x y : Config w}
    (h : run P η c t=x) (g : step P η x=y) : run P η c (t+1)=y := by
  change (step P η)^[t+1] c=_
  rw [Function.iterate_succ_apply']; change step P η (run P η c t)=y; rw [h]; exact g
private theorem addAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.add i j k)) (v : BitVec w) (hv : c.mem j+c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem subAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.sub i j k)) (v : BitVec w) (hv : c.mem j-c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem branchAt {w i ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.bltz i label)) (v : Bool) (hv : (c.mem i).msb=v) :
    step P η c=go c (if v then label else ep+1) := by cases v <;> simp [step,hp,h,go,hv]
private theorem jumpAt {w ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.jmp label)) : step P η c=go c label := by simp [step,hp,h,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b < 2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a < b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a < b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private theorem storeAt {w i j ep a : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.store i j)) (ha : (c.mem i).toNat=a) (val : BitVec w) (hv : c.mem j=val) :
    step P η c=put c (ep+1) a val := by simp [step,hp,h,put,Config.assign,ha,hv]


private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega


private theorem wide {w a : ℕ} (h : a < 2^(w-1)) : a < 2^w :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
private theorem natWord {w a : ℕ} (h : a < 2^w) : (BitVec.ofNat w a).toNat=a := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private theorem oneAt {w i ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.one i)) : step P η c=put c (ep+1) i 1 := by
  simp [step,hp,h,put,Config.assign]

private theorem eqMemSpace {w : ℕ} {c d : Config w} (h : c.mem=d.mem) : usedCells c=usedCells d := by
  simp only [usedCells,h]
private theorem addSpace {w : ℕ} {c d : Config w} (fin : Finset ℕ)
    (h : ∀ i∉fin, d.mem i=c.mem i) : usedCells d ≤ usedCells c+(fin.card:ℕ) := by
  have sub : {i:ℕ | d.mem i ≠ 0}⊆ {i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ) := by
    intro i hi
    by_cases h1 : i∈fin
    · exact Or.inr h1
    · left; change c.mem i ≠ 0; change d.mem i ≠ 0 at hi; rwa [h i h1] at hi
  calc
    _ ≤ ({i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ)).encard := Set.encard_mono sub
    _ ≤ _ := by simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard] using
        Set.encard_union_le {i:ℕ | c.mem i ≠ 0} (fin:Set ℕ)
private theorem updatedSpace {w : ℕ} {c d : Config w} {i : ℕ} (h : ∀ a ≠ i, d.mem a=c.mem a) :
    usedCells d ≤ usedCells c+1 := by
  simpa using addSpace {i} (fun a ha => h a (by simpa using ha))
private theorem stepSpace {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) :
    usedCells (step P η c) ≤ usedCells c+1 := by
  have unchanged {d : Config w} (h : d.mem=c.mem) : usedCells d ≤ usedCells c+1 := by
    rw [eqMemSpace h]; exact le_self_add
  cases h:P[c.pc]? with
  | none => exact unchanged (by simp [step,h])
  | some op =>
    cases op with
    | halt => exact unchanged (by simp [step,h])
    | bltz j label => apply unchanged; simp [step,h]; split <;> rfl
    | jmp label => exact unchanged (by simp [step,h])
    | write j => exact unchanged (by simp [step,h])
    | read j =>
      cases hx:c.input with
      | nil => exact unchanged (by simp [step,h,hx])
      | cons x xs =>
        apply updatedSpace (i:=j)
        intro i hi; simp [step,h,hx,Config.assign,Function.update,hi]
    | store i j =>
      apply updatedSpace (i:=(c.mem i).toNat)
      intro a ha; simp [step,h,Config.assign,Function.update,ha]
    | one i | coin i | load i _ | add i _ _ | sub i _ _ | mul i _ _ | udiv i _ _ | umod i _ _ | band i _ _ | bor i _ _ | bxor i _ _ | shl i _ _ | shr i _ _ =>
      apply updatedSpace (i:=i)
      intro a ha
      simp [step,h,Config.assign,Function.update,ha]
private theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (r t : ℕ) :
    run P η c (r+t)=run P η (run P η c r) t := by
  rw [Nat.add_comm r t,run,Function.iterate_add_apply]; rfl
private theorem runSpace {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ) :
    usedCells (run P η c n) ≤ usedCells c+(n:ℕ) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [runAdd]
    exact (stepSpace P η (run P η c n)).trans (by push_cast; simp only [←add_assoc]; gcongr)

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

private theorem spend {x y z : ℕ∞} {i j b : ℕ} (h : x ≤ y+(i:ℕ)) (k : y ≤ z+(j:ℕ)) (hb : j+i ≤ b) :
    x ≤ z+(b:ℕ) := calc
  _ ≤ y+(i:ℕ) := h
  _ ≤ (z+(j:ℕ))+(i:ℕ) := by gcongr
  _ ≤ z+(b:ℕ) := by rw [add_assoc,←Nat.cast_add]; gcongr

private def Quiet {w : ℕ} (c d : Config w) := d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos

private abbrev seed := NativeFIFO.seededSnapshot

private structure Header {w : ℕ} (c : Config w) (a rest len : ℕ) : Prop where
  zero : c.mem 0=0
  one : c.mem 1=1
  two : c.mem 2=BitVec.ofNat w 2
  ptr : c.mem 27=BitVec.ofNat w a
  count : c.mem 28=BitVec.ofNat w rest
  value : c.mem 29=BitVec.ofNat w len
  stride : c.mem 30=BitVec.ofNat w 5

private def Frame {w : ℕ} (c d : Config w) (a n : ℕ) :=
  ∀ i ≥ 3, i≠10 → i≠27 → i≠28 → ¬ inSpan a n i → d.mem i=c.mem i

private theorem padOne {w a n len : ℕ} (η : ℕ→BitVec w) (c : Config w) (hp:c.pc=3)
    (header : Header c a (n+1) len) (low : 31 ≤ a) (aw : a+7 < 2^(w-1))
    (nw : n+1 < 2^(w-1)) (clear : ZeroRange c a 7) :
    let d:=run seed η c 10;
    d.pc=3 ∧ Header d (a+7) n len ∧ ScanSlot d a 7 [.use true len] ∧
    Frame c d a 7 ∧ ∀ j ≤ 10, Quiet c (run seed η c j) := by
  obtain ⟨r0,r1,r2,r27,r28,r29,r30⟩:=header
  have wh (k : ℕ) (hk:k ≤ a+7) : (BitVec.ofNat w k).toNat=k := natWord (wide (by omega))
  have sg : (BitVec.ofNat w n).msb=false := by
    have g:=smallDiff (w:=w) (n+1) 1 nw (by omega)
    simpa [BitVec.ofNat_add] using g
  have lowLeft (i : ℕ) (u:i<31) : i≠a := by omega
  have lowRight (i : ℕ) (u:i<31) : a≠i := by omega
  have lowPlus (i m : ℕ) (u:i<31) : i≠a+m := by omega
  have plusLow (m i : ℕ) (u:i<31) : a+m≠i := by omega
  have modSmall (k : ℕ) (hk:k ≤ a+7) : k%2^w=k := Nat.mod_eq_of_lt (wide (by omega))
  have sum2 : (1:BitVec w)+1=BitVec.ofNat w 2 := by change BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w (1+1); rw [BitVec.ofNat_add]
  have sum7 : BitVec.ofNat w 2+BitVec.ofNat w 5=BitVec.ofNat w 7 := by change BitVec.ofNat w 2+BitVec.ofNat w 5=BitVec.ofNat w (2+5); rw [BitVec.ofNat_add]

  let x1:=put c 4 10 (BitVec.ofNat w n)
  have p1 : seed[3]?=some (.sub 10 28 1) :=rfl
  have h1 : run seed η c 1=x1 :=next (show run seed η c 0=c by rfl) (subAt hp p1 _ (by simp (disch := omega) [r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x2:=go x1 5
  have p2 : seed[4]?=some (.bltz 10 13) :=rfl
  have h2 : run seed η c 2=x2 :=next h1 (branchAt rfl p2 false (by simp (disch := omega) [x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x3:=put x2 6 28 (BitVec.ofNat w n)
  have p3 : seed[5]?=some (.add 28 10 0) :=rfl
  have h3 : run seed η c 3=x3 :=next h2 (addAt rfl p3 _ (by simp (disch := omega) [x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x4:=put x3 7 a (1)
  have p4 : seed[6]?=some (.store 27 1) :=rfl
  have h4 : run seed η c 4=x4 :=next h3 (storeAt rfl p4 (a:=a) (by simp (disch := omega) [x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]) _ (by simp (disch := omega) [x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x5:=put x4 8 27 (BitVec.ofNat w (a+1))
  have p5 : seed[7]?=some (.add 27 27 1) :=rfl
  have h5 : run seed η c 5=x5 :=next h4 (addAt rfl p5 _ (by simp (disch := omega) [x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x6:=put x5 9 (a+1) (BitVec.ofNat w 2)
  have p6 : seed[8]?=some (.store 27 2) :=rfl
  have h6 : run seed η c 6=x6 :=next h5 (storeAt rfl p6 (a:=(a+1)) (by simp (disch := omega) [x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]) _ (by simp (disch := omega) [x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x7:=put x6 10 27 (BitVec.ofNat w (a+2))
  have p7 : seed[9]?=some (.add 27 27 1) :=rfl
  have h7 : run seed η c 7=x7 :=next h6 (addAt rfl p7 _ (by simp (disch := omega) [x6,x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc] <;> (abel_nf <;> simp [two_nsmul,sum2])))
  let x8:=put x7 11 (a+2) (BitVec.ofNat w len)
  have p8 : seed[10]?=some (.store 27 29) :=rfl
  have h8 : run seed η c 8=x8 :=next h7 (storeAt rfl p8 (a:=(a+2)) (by simp (disch := omega) [x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]) _ (by simp (disch := omega) [x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x9:=put x8 12 27 (BitVec.ofNat w (a+7))
  have p9 : seed[11]?=some (.add 27 27 30) :=rfl
  have h9 : run seed η c 9=x9 :=next h8 (addAt rfl p9 _ (by simp (disch := omega) [x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r27,r28,r29,r30,sg,wh,modSmall,lowLeft,lowRight,lowPlus,plusLow,sum2,sum7,add_assoc,BitVec.ofNat_add,Nat.add_assoc]))
  let x10:=go x9 3
  have p10 : seed[12]?=some (.jmp 3) :=rfl
  have h10 : run seed η c 10=x10 :=next h9 (jumpAt rfl p10)
  dsimp only; rw [h10]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · constructor <;> simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r29,r30,lowLeft,lowRight,lowPlus,plusLow]
  · refine ⟨by simp,?_,?_,?_⟩
    · simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r29,r30,lowLeft,lowRight,lowPlus,plusLow]
    · intro i hi; change i<2 at hi; interval_cases i <;> simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r29,r30,lowLeft,lowRight,lowPlus,plusLow] <;> rfl
    · intro i lo hi; change 3 ≤ i at lo
      have u:a+i≠a:=by omega
      have v:a+i≠a+1:=by omega
      have wv:a+i≠a+2:=by omega
      rw [show x10.mem (a+i)=c.mem (a+i) by simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r29,r30,lowLeft,lowRight,lowPlus,plusLow,u,v,wv,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]]; exact clear i hi
  · intro j low1 n10 n27 n28 outside; unfold inSpan at outside
    have u:j≠a:=by omega
    have v:j≠a+1:=by omega
    have x:j≠a+2:=by omega
    simp (disch := omega) [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,r0,r1,r2,r29,r30,lowLeft,lowRight,lowPlus,plusLow,n10,n27,n28,u,v,x]
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
    · rw [h4]; exact ⟨rfl,rfl,rfl⟩
    · rw [h5]; exact ⟨rfl,rfl,rfl⟩
    · rw [h6]; exact ⟨rfl,rfl,rfl⟩
    · rw [h7]; exact ⟨rfl,rfl,rfl⟩
    · rw [h8]; exact ⟨rfl,rfl,rfl⟩
    · rw [h9]; exact ⟨rfl,rfl,rfl⟩
    · rw [h10]; exact ⟨rfl,rfl,rfl⟩

private theorem padStop {w a len : ℕ} (η : ℕ→BitVec w) (c : Config w) (hp:c.pc=3)
    (header : Header c a 0 len) (wideOne : 1 < 2^(w-1)) :
    let d:=run seed η c 2;
    d.pc=13 ∧ Frame c d a 0 ∧ ∀ j ≤ 2, Quiet c (run seed η c j) := by
  let x:=put c 4 10 ((0:BitVec w)-1)
  have h1 : run seed η c 1=x:=next (show run seed η c 0=c by rfl)
    (subAt hp (show seed[3]?=some (.sub 10 28 1) by rfl) _ (by simp [header.count,header.one]))
  have sign : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true
    rw [smallDiff _ _ (by omega) wideOne]; decide
  have h2 : run seed η c 2=go x 13:=next h1
    (branchAt rfl (show seed[4]?=some (.bltz 10 13) by rfl) true (by simpa [x] using sign))
  dsimp only;rw [h2]; refine ⟨rfl,?_,?_⟩
  · intro j _ nj _ _ _;simp [x,nj]
  · intro j hj;interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1];exact ⟨rfl,rfl,rfl⟩
    · rw [h2];exact ⟨rfl,rfl,rfl⟩

private theorem padLoop {w len : ℕ} (η : ℕ→BitVec w) (n a : ℕ) (c : Config w)
    (hp:c.pc=3) (header : Header c a n len) (low : 31 ≤ a)
    (aw : a+7*n+4 < 2^(w-1)) (clear : ZeroRange c a (7*n)) :
    let d:=run seed η c (10*n+2);
    d.pc=13 ∧ (∀ j<n, ScanSlot d (a+7*j) 7 [.use true len]) ∧
    Frame c d a (7*n) ∧ ∀ j ≤ 10*n+2, Quiet c (run seed η c j) := by
  induction n generalizing a c with
  | zero =>
    obtain ⟨stop,frame,tr⟩:=padStop η c hp header (by omega)
    exact ⟨stop,by simp,frame,tr⟩
  | succ n ih =>
    dsimp only
    let middleC:=run seed η c 10
    have bound:a+7 < 2^(w-1):=by omega
    obtain ⟨p3,head,firstSlot,frame,trace⟩:=padOne η c hp header low bound (by omega) (fun j hj=>clear j (by omega))
    have clearTail:ZeroRange middleC (a+7) (7*n):=by
      intro j hj
      have hx:=frame (a+7+j) (by omega) (by omega) (by omega) (by omega) (by unfold inSpan;omega)
      exact hx.trans (by simpa only [Nat.add_assoc] using clear (7+j) (by omega))
    obtain ⟨done,later,frame2,tr2⟩:=ih (a+7) middleC p3 head (by omega) (by omega) clearTail
    have timing : 10*(n+1)+2=10+(10*n+2) := by omega
    rw [timing,runAdd]
    refine ⟨done,?_,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        apply slotCongr firstSlot
        intro i hi; unfold inSpan at hi
        exact frame2 i (by omega) (by omega) (by omega) (by omega) (by unfold inSpan;omega)
      | succ j =>
        convert later j (by omega) using 1 <;> omega
    · intro i li n10 n27 n28 outside
      unfold inSpan at outside
      exact (frame2 i li n10 n27 n28 (by unfold inSpan;omega)).trans (frame i li n10 n27 n28 (by unfold inSpan;omega))
    · intro j hj
      by_cases small:j ≤ 10
      · exact trace j small
      · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (show 10 ≤ j by omega)
        rw [runAdd]
        obtain ⟨a1,a2,a3⟩:=trace 10 le_rfl
        obtain ⟨b1,b2,b3⟩:=tr2 v (by omega)
        exact ⟨b1.trans a1,b2.trans a2,b3.trans a3⟩

private theorem preamble {w : ℕ} (η : ℕ→BitVec w) (c : Config w) (hp : c.pc=0) :
    let d:=run seed η c 3;
    d.pc=3 ∧ d.mem 0=0 ∧ d.mem 1=1 ∧ d.mem 2=BitVec.ofNat w 2 ∧
    (∀ i≥3, d.mem i=c.mem i) ∧ ∀ j≤3, Quiet c (run seed η c j) := by
  let x:=put c 1 1 1
  have h1:run seed η c 1=x:=next (show run seed η c 0=c by rfl) (oneAt hp (show seed[0]?=some (.one 1) by rfl))
  let y:=put x 2 0 0
  have h2:run seed η c 2=y:=next h1 (subAt rfl (show seed[1]?=some (.sub 0 1 1) by rfl) _ (by simp [x]))
  let z:=put y 3 2 (BitVec.ofNat w 2)
  have sum2 : (1:BitVec w)+1=BitVec.ofNat w 2 := by change BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w (1+1); rw [BitVec.ofNat_add]
  have h3:run seed η c 3=z:=next h2 (addAt rfl (show seed[2]?=some (.add 2 1 1) by rfl) _ (by simpa [x,y] using sum2))
  dsimp only;rw [h3];refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [x,y,z]
  · simp [x,y,z]
  · simp [x,y,z]
  · intro i hi;simp [x,y,z,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]
  · intro j hj;interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1];exact ⟨rfl,rfl,rfl⟩
    · rw [h2];exact ⟨rfl,rfl,rfl⟩
    · rw [h3];exact ⟨rfl,rfl,rfl⟩

private theorem actualLength (T : List ℕ) (o : Op) : TextScan.nextLength T.length o=(o.apply T).length := by
  cases o with
  | qry q pat => rfl
  | ins p x => simp [TextScan.nextLength,Op.apply];omega
  | del p => by_cases hp : p<T.length <;> simp [TextScan.nextLength,Op.apply,List.length_eraseIdx,hp]

private theorem planLength (ops : List Op) (n : ℕ) : (TextScan.editPlans n ops).length=ops.length := by
  induction ops generalizing n with | nil=>rfl | cons x xs ih=>simp [TextScan.editPlans,ih]

private theorem identityPlans (n padding : ℕ) :
    TextScan.editPlans n (List.replicate padding (.qry .oneH []))=List.replicate padding [.use true n] := by
  induction padding with
  | zero=>rfl
  | succ p ih=>simp [List.replicate_succ,TextScan.editPlans,TextScan.ofOp,TextScan.nextLength,ih]

private theorem plansAppend (T : List ℕ) (ops : List Op) (n : ℕ) :
    TextScan.editPlans T.length (ops++List.replicate n (.qry .oneH []))=
      TextScan.editPlans T.length ops++List.replicate n [.use true (ops.foldl (fun x o=>o.apply x) T).length] := by
  induction ops generalizing T with
  | nil=>simpa [TextScan.editPlans] using identityPlans T.length n
  | cons x xs ih=>simp [TextScan.editPlans,actualLength,ih]

private theorem frozenLinked : ∀ i<(frozenSnapshotRAM 13 280).length, seed[13+i]?=(frozenSnapshotRAM 13 280)[i]? := by
  intro i hi
  let pre : Program:=[.one 1,.sub 0 1 1,.add 2 1 1,.sub 10 28 1,.bltz 10 13,.add 28 10 0,
    .store 27 1,.add 27 27 1,.store 27 2,.add 27 27 1,.store 27 29,.add 27 27 30,.jmp 3]
  change ((pre++frozenSnapshotRAM 13 280)++[.read 0])[pre.length+i]?=_
  rw [List.getElem?_append_left (show pre.length+i<(pre++frozenSnapshotRAM 13 280).length by simp; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem capacity (n : ℕ) : 2^Nat.clog 2 n ≤ 2*max 1 n := by
  by_cases hn : 1 < n
  · have h:=Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    rw [Nat.pred_eq_sub_one] at h
    have positive:=Nat.clog_pos (by decide : 1 < 2) hn
    calc
      _ = 2^(Nat.clog 2 n-1)*2 := by rw [←pow_succ]; congr 1; omega
      _ ≤ _ := by omega
  · rw [Nat.clog_of_right_le_one (by omega),pow_zero]; omega
private theorem padDeadline (old now jobs : ℕ) (current:2 ≤ now) (drift:old ≤ now+phaseLength old)
    (arrivals : jobs ≤ phaseLength old) :
    let m:=2^Nat.clog 2 jobs; let first:=(phaseLength now+1)/2; let factor:=1+Nat.clog 2 now;
    3+(10*(m-jobs)+2)+first*(100000*factor) ≤ first*(131072*factor) := by
  intro m first factor
  have jn: jobs ≤ now := by unfold phaseLength at *;omega
  have soft : m ≤ 2*now := (capacity jobs).trans (by omega)
  have cap:now≤16*first:=by dsimp [first];unfold phaseLength;omega
  have pos : 1 ≤ first:=by omega
  have cost : 3+(10*(m-jobs)+2) ≤ 325*first := by omega
  have pf : 1 ≤ factor:=by dsimp [factor];omega
  have scale : 325*first ≤ (325*first)*factor := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ (325*first)*factor+first*(100000*factor) := Nat.add_le_add_right (cost.trans scale) _
    _ ≤ first*(131072*factor) := by nlinarith [Nat.zero_le (first*factor)]

private theorem staysStopped {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w)
    (h:¬jobRunning P c) : step P η c=c := by
  cases cmd:P[c.pc]? with
  | none => simp [step,cmd]
  | some op =>
    cases op with
    | halt=>simp [step,cmd]
    | read i=>simp [jobRunning,cmd] at h; simp [step,cmd,h]
    | _=>simp [jobRunning,cmd] at h

private theorem keepState {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w)
    (h:step P η c=c) (n : ℕ) : run P η c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h

theorem solution (worker : FrozenSnapshotSpec)
    (old now : ℕ) (T : List ℕ) (edits : List Op) (current : 2 ≤ now)
    (drift : old ≤ now+phaseLength old) (before : T.length ≤ old) (arrivals : edits.length ≤ phaseLength old) :
    let m:=2^Nat.clog 2 edits.length; let resultText:=edits.foldl (fun x o=>o.apply x) T;
    ∀ (w : ℕ) (η : ℕ→BitVec w) (c : Config w) (a b previous result size : ℕ),
      c.pc=0 → c.input=[] → c.mem 20=BitVec.ofNat w 7 → c.mem 21=BitVec.ofNat w (7*m) →
      c.mem 22=BitVec.ofNat w a → c.mem 23=BitVec.ofNat w b →
      c.mem 25=BitVec.ofNat w previous → c.mem 26=BitVec.ofNat w result →
      c.mem 27=BitVec.ofNat w (a+7*edits.length) → c.mem 28=BitVec.ofNat w (m-edits.length) →
      c.mem 29=BitVec.ofNat w resultText.length → c.mem 30=BitVec.ofNat w 5 →
      31 ≤ a → 31 ≤ b → 31 ≤ previous → 31 ≤ result → 7*m ≤ size → 1+2*T.length ≤ size →
      a+size+4 < 2^(w-1) → b+size+4 < 2^(w-1) → previous+size+4 < 2^(w-1) → result+2*size+4 < 2^(w-1) →
      scanApart a size b size → scanApart previous size a size → scanApart previous size b size →
      scanApart a size result (2*size) → scanApart b size result (2*size) → scanApart previous size result (2*size) →
      ScanLayer c a 7 (TextScan.editPlans T.length edits) → ZeroRange c (a+7*edits.length) (size-7*edits.length) →
      ZeroRange c b size → ScanSlot c previous size (T.map TextScan.emit) → ZeroRange c result (2*size) →
      ∃ steps, steps ≤ ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now)) ∧
        (∀ j < steps, jobRunning seededSnapshot (run seededSnapshot η c j)) ∧
        let d:=run seededSnapshot η c steps;
        d.pc=280 ∧ IsCompleted seededSnapshot d ∧ ScanSlot d result (2*size) (resultText.map TextScan.emit) ∧
        ZeroRange d previous size ∧ ZeroRange d a size ∧ ZeroRange d b size ∧
        (∀ i≥31, ¬inSpan previous size i → ¬inSpan a size i → ¬inSpan b size i → ¬inSpan result (2*size) i → d.mem i=c.mem i) ∧
        ∀ j ≤ steps, let z:=run seededSnapshot η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          usedCells z≤usedCells c+(115+45*m+2*T.length : ℕ) := by
  intro m resultText w η c a b previous result size hp empty h20 h21 h22 h23 h25 h26 h27 h28 h29 h30 la lb lp lr
    sizePad sizeT aw bw pw dw ab pa pb ar br pr realLeaves blank freeB oldText freeResult
  let n:=edits.length
  let pad:=m-n
  let cursor:=a+7*n
  let seedSteps:=3+(10*pad+2)
  let first:=run seed η c 3
  let filled:=run seed η c seedSteps
  have nm:n ≤ m := Nat.le_pow_clog (by decide) _
  have width:7*n+7*pad=7*m := by dsimp [pad];omega
  have eqFilled:filled=run seed η first (10*pad+2):=runAdd seed η c 3 _
  obtain ⟨firstPC,f0,f1,f2,unchanged,tr0⟩:=preamble η c hp
  have firstHeader : Header first cursor pad resultText.length :=
    ⟨f0,f1,f2,(unchanged 27 (by decide)).trans h27,(unchanged 28 (by decide)).trans h28,
      (unchanged 29 (by decide)).trans h29,(unchanged 30 (by decide)).trans h30⟩
  have firstClear:ZeroRange first cursor (7*pad) := by
    intro j hj
    exact (unchanged (cursor+j) (by dsimp [cursor];omega)).trans (blank j (by change j<size-7*n;omega))
  obtain ⟨fPC,dummies,covered,trPad⟩:=padLoop η pad cursor first firstPC firstHeader (by dsimp [cursor];omega)
    (by dsimp [cursor];omega) firstClear
  rw [←eqFilled] at fPC dummies covered
  have frame (i : ℕ) (lo:3 ≤ i) (no10:i ≠ 10) (no27:i ≠ 27) (no28:i ≠ 28) (outside:¬inSpan cursor (7*pad) i) :
      filled.mem i=c.mem i := (covered i lo no10 no27 no28 outside).trans (unchanged i lo)
  have dataFrame (i : ℕ) (li:31 ≤ i) (outside : ¬inSpan cursor (7*pad) i) : filled.mem i=c.mem i :=
    frame i (by omega) (by omega) (by omega) (by omega) outside
  have outer (i : ℕ) (outside : ¬inSpan a size i) : ¬inSpan cursor (7*pad) i := by
    dsimp [inSpan,cursor] at *;omega
  have reg (j : ℕ) (lo:11 ≤ j) (hi:j ≤ 26) : filled.mem j=c.mem j :=
    frame j (by omega) (by omega) (by omega) (by omega) (by dsimp [inSpan,cursor];omega)
  have layers : ScanLayer filled a 7 (TextScan.editPlans T.length (edits++List.replicate pad (.qry .oneH []))) := by
    intro j f hj
    rw [plansAppend] at hj
    have pl : (TextScan.editPlans T.length edits).length=n:=planLength edits T.length
    by_cases inReal:j<n
    · rw [List.getElem?_append_left (by omega)] at hj
      apply slotCongr (realLeaves j f hj)
      intro i hi; unfold inSpan at hi
      exact dataFrame i (by omega) (by dsimp [inSpan,cursor];omega)
    · rw [List.getElem?_append_right (by omega),pl] at hj
      by_cases good:j-n<pad
      · have fe : f=[TextScan.use true resultText.length] := by
          rw [List.getElem?_replicate_of_lt good] at hj
          exact (Option.some.inj hj).symm
        rw [fe]
        convert dummies (j-n) good using 1 <;> dsimp [cursor] <;> omega
      · rw [List.getElem?_eq_none (by simp;omega)] at hj
        contradiction
  have tail : ZeroRange filled (a+7*m) (size-7*m) := by
    intro j hj
    have f:=dataFrame (a+7*m+j) (by omega) (by dsimp [inSpan,cursor];omega)
    have addrEq:a+7*m+j=(a+7*n)+(7*pad+j):=by omega
    rw [addrEq] at f
    rw [addrEq]
    exact f.trans (blank (7*pad+j) (by change 7*pad+j<size-7*n;omega))
  have preserve {u z : ℕ} (lu:31 ≤ u) (sep:scanApart u z a size) (i : ℕ) (hi:inSpan u z i) : filled.mem i=c.mem i :=
    dataFrame i (by unfold inSpan at hi;omega) (outer i (by unfold inSpan scanApart at *; omega))
  have spare : ZeroRange filled b size := zeroCongr freeB (preserve lb ab.symm)
  have oldSlot : ScanSlot filled previous size (T.map TextScan.emit) := slotCongr oldText (preserve lp pa)
  have free : ZeroRange filled result (2*size) := zeroCongr freeResult (preserve lr ar.symm)
  obtain ⟨ticks,cost,stop,answer,clearOld,clearA,clearB,finalMem,workTrace⟩:=worker old now T edits current drift before arrivals
    seed 13 280 frozenLinked w η filled a b previous result size fPC
    ((reg 20 (by decide) (by decide)).trans h20) ((reg 21 (by decide) (by decide)).trans h21)
    ((reg 22 (by decide) (by decide)).trans h22) ((reg 23 (by decide) (by decide)).trans h23)
    ((reg 25 (by decide) (by decide)).trans h25) ((reg 26 (by decide) (by decide)).trans h26)
    (by omega) (by omega) (by omega) (by omega) sizePad sizeT aw bw pw dw ab pa pb ar br pr
    layers tail spare oldSlot free
  have prepIO (j : ℕ) (lim:j ≤ seedSteps) : Quiet c (run seed η c j) := by
    by_cases early:j ≤ 3
    · exact tr0 _ early
    · obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
      rw [runAdd]
      obtain ⟨x,y,z⟩:=trPad q (by dsimp [seedSteps] at lim;omega)
      obtain ⟨X,Y,Z⟩:=tr0 3 le_rfl
      exact ⟨x.trans X,y.trans Y,z.trans Z⟩
  let total:=seedSteps+ticks
  let endState:=run seed η c total
  have totalEq : endState=run seed η filled ticks:= runAdd seed η c seedSteps ticks
  have endPC : endState.pc=280:=totalEq▸stop
  have trace (j : ℕ) (hj:j ≤ total) :
      let z:=run seed η c j; Quiet c z ∧ usedCells z ≤ usedCells c+(115+45*m+2*T.length:ℕ) := by
    dsimp only
    by_cases early : j ≤ seedSteps
    · refine ⟨prepIO j early,(runSpace seed η c j).trans ?_⟩
      have bounded : j ≤ 115+45*m+2*T.length:=by dsimp [seedSteps,pad] at early;omega
      gcongr
    · obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le (show seedSteps ≤ j by omega)
      rw [runAdd]
      obtain ⟨x,y,z,N⟩:=workTrace q (by dsimp [total] at hj;omega)
      obtain ⟨X,Y,Z⟩:=prepIO seedSteps le_rfl
      refine ⟨⟨x.trans X,y.trans Y,z.trans Z⟩,?_⟩
      exact spend N (runSpace seed η c seedSteps) (by dsimp [seedSteps,pad];omega)
  have timeBound : total ≤ ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now)) :=
    (Nat.add_le_add_left cost seedSteps).trans (padDeadline old now n current drift arrivals)
  have reaches : ∃ r, (run seed η c r).pc=280:=⟨total,endPC⟩
  classical
  let r:=Nat.find reaches
  have pcR:(run seed η c r).pc=280:=Nat.find_spec reaches
  have limR:r ≤ total:=Nat.find_min' reaches endPC
  have inputR:(run seed η c r).input=[]:=((trace r limR).1.1).trans empty
  have blocked : IsCompleted seed (run seed η c r) :=
    ⟨⟨0,by rw [pcR];rfl⟩,inputR⟩
  have stable : step seed η (run seed η c r)=(run seed η c r) := by
    simp [step,pcR,show seed[280]?=some (.read 0) by rfl,inputR]
  have endAt : endState=run seed η c r := by
    obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le limR
    dsimp [endState];rw [hq,runAdd,keepState seed η _ stable]
  have prog (j : ℕ) (lt:j<r) : jobRunning seed (run seed η c j) := by
    by_contra bad
    obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le lt.le
    have same : run seed η c r=run seed η c j := by rw [hq,runAdd,keepState seed η _ (staysStopped seed η _ bad)]
    exact Nat.find_min reaches lt (by rw [←same];exact pcR)
  have outputEq : run seed η c r=run seed η filled ticks := endAt.symm.trans totalEq
  refine ⟨r,limR.trans timeBound,prog,pcR,blocked,?_,?_,?_,?_,?_,?_⟩
  · rw [outputEq];exact answer
  · rw [outputEq];exact clearOld
  · rw [outputEq];exact clearA
  · rw [outputEq];exact clearB
  · intro j low notPrev notA notB notDst
    rw [outputEq];exact (finalMem j (by omega) notPrev notA notB notDst).trans (dataFrame j low (outer j notA))
  · intro j hj
    obtain ⟨⟨x,y,z⟩,s⟩:=trace j (hj.trans limR)
    exact ⟨x,y,z,s⟩
