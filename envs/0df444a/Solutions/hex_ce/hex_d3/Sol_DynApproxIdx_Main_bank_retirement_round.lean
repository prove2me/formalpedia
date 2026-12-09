-- Prove2me | solution 1 for DynApproxIdx.Main.bank_retirement_round
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:00:06.500596+00:00
-- url     : https://prove2.me/submissions/919d8d3d-6423-44b7-af70-3a0788976ace

import Definitions.hex_fc.hex_b5.Def_DynApproxIdx_Main_BankRetirementLoop

open DynApproxIdx.Main DynBrooks

private theorem next {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) :
    bankRun L ω c (n+1) = bankStep L ω (bankRun L ω c n) :=
  Function.iterate_succ_apply' _ _ _

private theorem addTime {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n r : ℕ) :
    bankRun L ω c (n+r) = bankRun L ω (bankRun L ω c n) r := by
  rw [Nat.add_comm n r,bankRun,Function.iterate_add_apply]
  rfl

private structure Passage {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c d : BankConfig w) (t : ℕ) : Prop where
  reached : bankRun L ω c t = d
  peak : ∀ a ≤ t, (bankRun L ω c a).cells.support.card ≤ c.cells.support.card

private theorem join {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c d e : BankConfig w} {t u : ℕ}
    (h : Passage L ω c d t) (h' : Passage L ω d e u) : Passage L ω c e (t+u) := by
  refine ⟨by rw [addTime,h.reached,h'.reached],?_⟩
  intro i hi
  by_cases hh : i ≤ t
  · exact h.peak i hh
  · have he : i=t+(i-t) := by omega
    rw [he,addTime,h.reached]
    have hfin := h.peak t le_rfl
    rw [h.reached] at hfin
    exact (h'.peak _ (by omega)).trans hfin

private structure Stable {w : ℕ} (b : ℕ) (c d : BankConfig w) (erased : ℕ) : Prop where
  keys : (bankKeys d b).card+erased = (bankKeys c b).card
  size : d.cells.support.card+erased = c.cells.support.card
  other : ∀ j ≠ b, ∀ a, d.cells (j,a)=c.cells (j,a)
  regs : ∀ a ≥ 2, d.cpu.mem a=c.cpu.mem a
  input : d.cpu.input=c.cpu.input
  output : d.cpu.output=c.cpu.output
  coins : d.cpu.coinPos=c.cpu.coinPos

private theorem stableJoin {w b e f : ℕ} {c d z : BankConfig w}
    (h : Stable b c d e) (h' : Stable b d z f) : Stable b c z (e+f) := by
  refine ⟨?_,?_,fun j hj a => (h'.other j hj a).trans (h.other j hj a),
    fun a ha => (h'.regs a ha).trans (h.regs a ha),h'.input.trans h.input,
    h'.output.trans h.output,h'.coins.trans h.coins⟩
  · have := h.keys; have := h'.keys; omega
  · have := h.size; have := h'.size; omega

private def decState {w : ℕ} (c : BankConfig w) (i loc : ℕ) (value : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i value with pc:=loc}}

private theorem stableDec {w : ℕ} (b : ℕ) (c : BankConfig w) (i pc : ℕ) (v : BitVec w) (hi : i<2) :
    Stable b c (decState c i pc v) 0 := by
  refine ⟨rfl,rfl,fun _ _ _ => rfl,?_,rfl,rfl,rfl⟩
  intro a ha
  simp [decState,Config.assign,show a≠i by omega]

private theorem splitCountdown {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w)
    (i ep dst : ℕ) (hp : c.cpu.pc=ep)
    (I₀ : L[ep]?=some (.core (.sub i i 4))) (I₁ : L[ep+1]?=some (.core (.bltz i dst))) :
    let v := c.cpu.mem i - c.cpu.mem 4
    Passage L ω c (decState c i (if v.msb then dst else ep+2) v) 2 := by
  let v := c.cpu.mem i-c.cpu.mem 4
  let c1 : BankConfig w := {c with cpu:=c.cpu.assign i v}
  have r1 : bankRun L ω c 1 = c1 := by
    change bankStep L ω c = _
    simp [bankStep,step,hp,I₀,List.getElem?_map,BankInstr.coreOpcode,c1,v]
  have pc1 : c1.cpu.pc=ep+1 := by simp [c1,Config.assign,hp]
  have r2 : bankRun L ω c 2 = decState c i (if v.msb then dst else ep+2) v := by
    rw [show 2=1+1 from rfl,next,r1]
    cases hs : v.msb <;> simp [bankStep,step,I₁,List.getElem?_map,BankInstr.coreOpcode,c1,decState,Config.assign,hp,hs]
  refine ⟨r2,?_⟩
  intro t ht
  interval_cases t
  · exact le_rfl
  · rw [r1]
  · rw [r2]; exact le_rfl

private theorem signPos {w n : ℕ} (hn : n < 2^(w-1)) : (BitVec.ofNat w n).msb = false := by
  have hw := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
  rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp; omega

private theorem decZero {w : ℕ} (hw : 0<w) : ((0:BitVec w)-1).msb = true := by
  rw [zero_sub]
  exact (congrArg BitVec.msb (BitVec.neg_one_eq_allOnes (w:=w))).trans (BitVec.msb_allOnes hw)

private theorem decPos {w : ℕ} (hw : 0<w) (n : ℕ) :
    BitVec.ofNat w (n+1)-1 = BitVec.ofNat w n := by
  have hh : 1 < 2^w := (Nat.one_lt_pow_iff (by omega : w ≠ 0)).mpr (by decide)
  simpa using (BitVec.ofNat_sub_ofNat_of_le (w:=w) (n+1) 1 hh (by omega))

private theorem keyMem {w : ℕ} (c : BankConfig w) (b a : ℕ) :
    a ∈ bankKeys c b ↔ c.cells (b,a) ≠ 0 := by
  simp only [bankKeys,Finset.mem_image,Finset.mem_filter,Finsupp.mem_support_iff]
  constructor
  · rintro ⟨⟨j,i⟩,⟨hm,rfl⟩,rfl⟩
    exact hm
  · exact fun h => ⟨(b,a),⟨h,rfl⟩,rfl⟩

private noncomputable def popState {w : ℕ} (c : BankConfig w) (b a loc : ℕ) : BankConfig w :=
  ⟨{c.cpu with pc:=loc},c.cells.erase (b,a)⟩

private theorem popJump {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w)
    (b ep dst : ℕ) (hpc : c.cpu.pc=ep) (I₀ : L[ep]?=some (.pop b)) (I₁ : L[ep+1]?=some (.core (.jmp dst)))
    (hn : (bankKeys c b).Nonempty) :
    let a := (bankKeys c b).min' hn
    let d := popState c b a dst
    Passage L ω c d 2 ∧ Stable b c d 1 := by
  let a := (bankKeys c b).min' hn
  have ha : a ∈ bankKeys c b := Finset.min'_mem _ _
  have hx : (b,a) ∈ c.cells.support := Finsupp.mem_support_iff.mpr ((keyMem _ _ _).mp ha)
  let c1 := popState c b a (ep+1)
  let d := popState c b a dst
  have r1 : bankRun L ω c 1 = c1 := by
    change bankStep L ω c = _
    simp [bankStep,hpc,I₀,hn,c1,popState,a]
  have r2 : bankRun L ω c 2 = d := by
    rw [show 2=1+1 from rfl,next,r1]
    change bankStep L ω (popState c b a (ep+1))=_
    simp [bankStep,step,List.getElem?_map,BankInstr.coreOpcode,I₁,popState,d]
  have hcard : d.cells.support.card+1=c.cells.support.card := by
    change (c.cells.erase (b,a)).support.card + 1 = _
    rw [Finsupp.support_erase,Finset.card_erase_add_one hx]
  have hkeys : bankKeys d b=(bankKeys c b).erase a := by
    ext x
    simp only [keyMem,Finset.mem_erase,d,popState,Finsupp.erase_apply]
    by_cases h : x=a <;> simp_all
  refine ⟨⟨r2,?_⟩,⟨?_,hcard,?_,fun _ _ => rfl,rfl,rfl,rfl⟩⟩
  · intro t ht
    interval_cases t
    · exact le_rfl
    · rw [r1]; change d.cells.support.card ≤ _; omega
    · rw [r2]; omega
  · rw [hkeys,Finset.card_erase_add_one ha]
  · intro j hj i
    simp [popState,hj]

private theorem descendZero {w i ep dst : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hw : 0<w) (hpc : c.cpu.pc=ep) (hz : c.cpu.mem i=0) (hone : c.cpu.mem 4=1)
    (I₀ : L[ep]?=some (.core (.sub i i 4))) (I₁ : L[ep+1]?=some (.core (.bltz i dst))) :
    Passage L ω c (decState c i dst (-1)) 2 := by
  have hh := splitCountdown L ω c i ep dst hpc I₀ I₁
  dsimp only at hh
  rw [hz,hone,decZero hw] at hh
  simpa only [if_true,zero_sub] using hh

private theorem descendPos {w i ep dst : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (n : ℕ) (hw : 0<w) (hn : n<2^(w-1)) (hpc : c.cpu.pc=ep) (hx : c.cpu.mem i=BitVec.ofNat w (n+1))
    (hone : c.cpu.mem 4=1) (I₀ : L[ep]?=some (.core (.sub i i 4))) (I₁ : L[ep+1]?=some (.core (.bltz i dst))) :
    Passage L ω c (decState c i (ep+2) (BitVec.ofNat w n)) 2 := by
  have hh := splitCountdown L ω c i ep dst hpc I₀ I₁
  dsimp only at hh
  rw [hx,hone,decPos hw,signPos hn] at hh
  simpa only [Bool.false_eq_true,if_false] using hh

private theorem loop {w ep dst b : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (hw : 0<w)
    (I₀ : L[ep]?=some (.core (.sub 0 0 4))) (I₁ : L[ep+1]?=some (.core (.bltz 0 dst)))
    (I₂ : L[ep+2]?=some (.core (.sub 1 1 4))) (I₃ : L[ep+3]?=some (.core (.bltz 1 dst)))
    (I₄ : L[ep+4]?=some (.pop b)) (I₅ : L[ep+5]?=some (.core (.jmp ep)))
    (n u : ℕ) (c : BankConfig w) (hn : n < 2^(w-1)) (hu : u < 2^(w-1))
    (hp : c.cpu.pc=ep) (h0 : c.cpu.mem 0=BitVec.ofNat w n) (h1 : c.cpu.mem 1=BitVec.ofNat w u)
    (h4 : c.cpu.mem 4=1) (hkeys : (bankKeys c b).card=n) :
    ∃ t d, 6*min n u+2 ≤ t ∧ t ≤ 6*min n u+4 ∧ d.cpu.pc=dst ∧
      Passage L ω c d t ∧ Stable b c d (min n u) := by
  induction n generalizing c u with
  | zero =>
    have hz : c.cpu.mem 0=0 := by simpa using h0
    have H := descendZero (ω:=ω) hw hp hz h4 I₀ I₁
    exact ⟨2,_,by simp,by simp,rfl,H,by simpa using stableDec b c 0 dst (-1) (by decide)⟩
  | succ n ih =>
    let c1 := decState c 0 (ep+2) (BitVec.ofNat w n)
    have H1 : Passage L ω c c1 2 := descendPos n hw (by omega) hp h0 h4 I₀ I₁
    have F1 : Stable b c c1 0 := stableDec b c _ _ _ (by decide)
    have one1 : c1.cpu.mem 4=1 := (F1.regs _ (by decide)).trans h4
    have xu : c1.cpu.mem 1=BitVec.ofNat w u := by simpa [c1,decState,Config.assign] using h1
    cases u with
    | zero =>
      have hz : c1.cpu.mem 1=0 := by simpa using xu
      have H2 := descendZero (ω:=ω) hw (show c1.cpu.pc=ep+2 from rfl) hz one1 I₂ I₃
      have F2 := stableDec b c1 1 dst (-1) (by decide)
      exact ⟨4,_,by simp,by simp,rfl,join H1 H2,by simpa using stableJoin F1 F2⟩
    | succ u =>
      let c2 := decState c1 1 (ep+4) (BitVec.ofNat w u)
      have H2 : Passage L ω c1 c2 2 := descendPos u hw (by omega) rfl xu one1 I₂ I₃
      have F2 : Stable b c1 c2 0 := stableDec b c1 _ _ _ (by decide)
      have hN : (bankKeys c2 b).card = n+1 := hkeys
      have non : (bankKeys c2 b).Nonempty := Finset.card_pos.mp (by omega)
      let d := popState c2 b ((bankKeys c2 b).min' non) ep
      obtain ⟨H3,F3⟩ := popJump L ω c2 b (ep+4) ep rfl I₄ I₅ non
      change Passage L ω c2 d 2 at H3
      change Stable b c2 d 1 at F3
      have H := join (join H1 H2) H3
      have F := stableJoin (stableJoin F1 F2) F3
      have hN' : (bankKeys d b).card=n := by have := F3.keys; omega
      have d0 : d.cpu.mem 0=BitVec.ofNat w n := by simp [d,popState,c2,c1,decState,Config.assign]
      have d1 : d.cpu.mem 1=BitVec.ofNat w u := by simp [d,popState,c2,decState,Config.assign]
      obtain ⟨t,z,tl,tu,hpc,hpath,hframe⟩ := ih u d (by omega) (by omega) rfl d0 d1
        ((F.regs _ (by decide)).trans h4) hN'
      have hmin : min (n+1) (u+1)=1+min n u := by omega
      refine ⟨6+t,z,by omega,by omega,hpc,join H hpath,?_⟩
      simpa only [Nat.zero_add,hmin] using stableJoin F hframe

theorem solution : RetirementBankSpec := by
  intro L b entry link w ω c m q r hw hwidth hp quota zero one hkeys
  dsimp only
  let n := m-sweptSlots m q r
  let u := sweepQuota m q
  have hn : n < 2^(w-1) := by dsimp [n]; omega
  have hu : u < 2^(w-1) := by
    have := Nat.div_le_self m q
    dsimp [u,sweepQuota]; omega
  have I₀ : L[entry]?=some (.count b 0) := link 0 (by decide)
  have I₁ : L[entry+1]?=some (.core (.add 1 2 3)) := link 1 (by decide)
  let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (BitVec.ofNat w n)}
  let c2 : BankConfig w := {c1 with cpu:=c1.cpu.assign 1 (BitVec.ofNat w u)}
  have r1 : bankRun L ω c 1 = c1 := by
    change bankStep L ω c = _
    simp [bankStep,hp,I₀,c1,hkeys,n]
  have r2 : bankRun L ω c 2 = c2 := by
    rw [show 2=1+1 from rfl,next,r1]
    simp [bankStep,step,I₁,List.getElem?_map,BankInstr.coreOpcode,c1,c2,Config.assign,hp,quota,zero,u]
  have H : Passage L ω c c2 2 := by
    refine ⟨r2,?_⟩
    intro i hi
    interval_cases i
    · exact le_rfl
    · rw [r1]
    · rw [r2]
  have F : Stable b c c2 0 := by
    refine ⟨rfl,rfl,fun _ _ _ => rfl,?_,rfl,rfl,rfl⟩
    intro a ha
    simp [c2,c1,Config.assign,show a≠0 by omega,show a≠1 by omega]
  have hpc : c2.cpu.pc = entry+2 := by simp [c2,c1,Config.assign,hp]
  have h0 : c2.cpu.mem 0=BitVec.ofNat w n := by simp [c2,c1,Config.assign]
  have h1 : c2.cpu.mem 1=BitVec.ofNat w u := by simp [c2,Config.assign]
  have h4 : c2.cpu.mem 4=1 := (F.regs _ (by decide)).trans one
  obtain ⟨t,z,tl,tu,hpc',path,fr⟩ := loop (ep:=entry+2) (dst:=entry+8) (b:=b) L ω hw
    (link 2 (by decide)) (link 3 (by decide)) (link 4 (by decide)) (link 5 (by decide))
    (link 6 (by decide)) (link 7 (by decide)) n u c2 hn hu hpc h0 h1 h4 hkeys
  have hsum : sweptSlots m q (r+1) = sweptSlots m q r + min n u := by
    dsimp [n,u,sweptSlots]
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hdelta : sweptSlots m q (r+1)-sweptSlots m q r = min n u := by omega
  have hf := stableJoin F fr
  simp only [Nat.zero_add] at hf
  have hall := join H path
  rw [hdelta]
  refine ⟨2+t,by omega,by omega,?_⟩
  rw [hall.reached]
  refine ⟨hpc',?_,hf.size,hf.other,hf.regs,hf.input,hf.output,hf.coins,hall.peak⟩
  have hcount := hf.keys
  dsimp only [n] at hcount
  omega
