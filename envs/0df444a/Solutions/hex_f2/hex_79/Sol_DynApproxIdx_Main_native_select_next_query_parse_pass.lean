-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_next_query_parse_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:29:34.461945+00:00
-- url     : https://prove2.me/submissions/52a4bafd-75b5-4089-9ccb-831f9876bda6

import Definitions.hex_1f.hex_7a.Def_DynApproxIdx_Main_NativeQueryLevelRoute
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeQueryLevelRoute
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.TemporarySideJournal (observe)
set_option maxHeartbeats 2300000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem oneTime {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    run P η s (i+1)=step P η (run P η s i) := by rw [consecutive];rfl

private theorem prepareRun (R f j H : ℕ) (s : NatState) (low : 128 ≤ f) (room : f+26 < R) (jFit : j ≤ H)
    (levelFit : H < R) (ptr : s.mem 63=f) (idx : s.mem (f+24)=j) (depth : s.mem (f+25)=H) :
    ∃ d,BEval R prepare s 4 d ∧ d.mem 9=mark j H ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉([7,8,9] : List ℕ) → d.mem i=s.mem i := by
  have data : NativeNumericFormation.wordsAt s.mem (f+24) [j,H] := by
    intro i hi
    have choices : i=0 ∨ i=1 := by simp at hi;omega
    rcases choices with rfl|rfl <;> assumption
  obtain ⟨a,stepA,aRegs,af,ai,ao,heapA⟩:=native_save_and_restore_errata_call_frame.2.1
    R f 24 [7,8] [j,H] s low (by simpa using room) ptr rfl (by decide) (by decide)
    (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> omega) data
  have r7 : a.mem 7=j := aRegs 0 7 _ rfl rfl
  have r8 : a.mem 8=H := aRegs 1 8 _ rfl rfl
  have g : (reg 7).small R a.mem ∧ (reg 8).small R a.mem :=
    ⟨⟨.inl (by decide),r7.symm ▸ (by omega : j<R)⟩,.inl (by decide),r8.symm ▸ levelFit⟩
  let d:=a.put 9 (mark j H)
  have update : BEval R classify a 2 d := by
    unfold classify
    by_cases still : j < H
    · have yes : (reg 7).eval a.mem < (reg 8).eval a.mem := by change a.mem 7<a.mem 8;omega
      have eq : (1+reg 7%2).eval a.mem=mark j H := by change 1+a.mem 7%2=_;simp [r7,mark,still]
      have yesStep : BEval R (.set 9 (1+reg 7%2)) a 1 d := by
        change BEval R _ a 1 (a.put 9 (mark j H))
        rw [←eq]
        exact .set ⟨by change 1<R;omega,g.1,by change 2<R;omega⟩
      exact .yes g yes yesStep
    · have no : (reg 8).eval a.mem ≤ (reg 7).eval a.mem := by change a.mem 8≤a.mem 7;omega
      have noStep : BEval R (.set 9 0) a 1 d := by
        change BEval R _ a 1 (a.put 9 (mark j H))
        rw [mark,if_neg still]
        exact .set (by change 0<R;omega)
      exact .no g no noStep
  have tag : d.mem 9=mark j H := by simp [d,NatState.put]
  refine ⟨d,.seq stepA update,tag,ai,ao,?_⟩
  intro i miss
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
  exact (by simp [d,NatState.put,Function.update_of_ne miss.2.2] : d.mem i=a.mem i).trans (heapA _ (by simp [miss.1,miss.2.1]))

private theorem signTag {w j H : ℕ} (width : 2 ≤ w) :
    let tag := BitVec.ofNat w (mark j H)
    ((0:BitVec w)-tag).msb=decide (j < H) ∧
    ((1:BitVec w)-tag).msb=decide (j < H ∧ j%2≠0) := by
  intro tag
  have pow : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) width
  have negOne : ((0:BitVec w)-1).msb=true := by
    change (-1#w).msb=true
    rw [BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes (by omega : 0<w)]
  have negTwo : ((0:BitVec w)-2).msb=true := by
    apply BitVec.msb_eq_true_iff_two_mul_ge.mpr
    have low : (0:BitVec w)<2 := by change (0:ℕ)<(BitVec.ofNat w 2).toNat;simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2<2^w)]
    rw [BitVec.toNat_sub_of_lt low]
    change 2^w ≤ 2*(2^w- (BitVec.ofNat w 2).toNat)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2<2^w)]
    omega
  by_cases live : j < H
  · have cases : j%2=0 ∨ j%2=1 := by omega
    rcases cases with even|odd
    · have value : tag=(1:BitVec w) := by simp [tag,mark,live,even]
      rw [value]
      exact ⟨by simpa only [live,decide_true] using negOne,by simp [even]⟩
    · have value : tag=(2:BitVec w) := by simp [tag,mark,live,odd]
      rw [value]
      have a : ((1:BitVec w)-2)=(0:BitVec w)-1 := by rw [show (2:BitVec w)=1+1 from (by norm_num),←sub_sub,sub_self]
      have v : decide (j < H ∧ j%2≠0)=true := by simp [live,odd]
      exact ⟨by simpa only [live,decide_true] using negTwo,by rw [a,v];exact negOne⟩
  · have posOne : (BitVec.ofNat w 1).msb=false := by
      apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 1<2^w)]
      omega
    simp [tag,mark,live,posOne]

private theorem rawRoute {w j H : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (pc pairs exit : ℕ)
    (width : 2 ≤ w) (entry : c.pc=pc) (placed : At P pc (route pc pairs exit))
    (tag : c.mem 9=BitVec.ofNat w (mark j H)) :
    ∃ t,t≤6 ∧ let d:=run P η c t
      d.pc=(if j < H then if j%2=0 then pc+7 else pairs else exit) ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀i,i≠10 → i≠11 → d.mem i=c.mem i) ∧ (∀i<t,¬IsCompleted P (run P η c i)) ∧
      ∀i≤t,(run P η c i).coinPos=c.coinPos := by
  have code0 : P[pc]?=some (.sub 10 10 10) := by simpa [route] using placed 0 (by change 0<7;decide)
  have code1 : P[pc+1]?=some (.sub 11 10 9) := by simpa [route] using placed 1 (by change 1<7;decide)
  have code2 : P[pc+2]?=some (.bltz 11 (pc+4)) := by simpa [route] using placed 2 (by change 2<7;decide)
  have code3 : P[pc+3]?=some (.jmp exit) := by simpa [route] using placed 3 (by change 3<7;decide)
  have code4 : P[pc+4]?=some (.one 11) := by simpa [route] using placed 4 (by change 4<7;decide)
  have code5 : P[pc+5]?=some (.sub 11 11 9) := by simpa [route] using placed 5 (by change 5<7;decide)
  have code6 : P[pc+6]?=some (.bltz 11 pairs) := by simpa [route] using placed 6 (by change 6<7;decide)
  let a:=c.assign 10 0
  let b:=a.assign 11 (0-c.mem 9)
  have s1 : run P η c 1=a := by
    rw [show (1:ℕ)=0+1 by decide,oneTime]
    simp [run,step,entry,code0,a]
  have s2 : run P η c 2=b := by
    rw [show (2:ℕ)=1+1 by decide,oneTime,s1]
    simp [step,a,b,Config.assign,entry,code1]
  have apc : a.pc=pc+1 := by simp [a,Config.assign,entry]
  have bpc : b.pc=pc+2 := by simp [a,b,Config.assign,entry,Nat.add_assoc]
  have sig := signTag (j:=j) (H:=H) width
  have first : (b.mem 11).msb=decide (j < H) := by simpa [a,b,Config.assign,tag] using sig.1
  by_cases live : j<H
  · let mid:={b with pc:=pc+4}
    let one:=mid.assign 11 1
    let minus:=one.assign 11 (1-c.mem 9)
    let d:={minus with pc:=if j%2=0 then pc+7 else pairs}
    have s3 : run P η c 3=mid := by
      rw [show (3:ℕ)=2+1 by decide,oneTime,s2];simp [mid,step,bpc,code2,first,live]
    have s4 : run P η c 4=one := by
      rw [show (4:ℕ)=3+1 by decide,oneTime,s3];simp [one,mid,step,code4]
    have s5 : run P η c 5=minus := by
      rw [show (5:ℕ)=4+1 by decide,oneTime,s4]
      have atOne : one.pc=pc+5 := by simp [one,mid,Config.assign,Nat.add_assoc]
      simp [minus,one,mid,step,a,b,Config.assign,atOne,code5]
    have s6 : run P η c 6=d := by
      rw [show (6:ℕ)=5+1 by decide,oneTime,s5]
      have atSub : minus.pc=pc+6 := by simp [minus,one,mid,Config.assign,Nat.add_assoc]
      have sign : (minus.mem 11).msb=decide (j%2≠0) := by simpa [minus,Config.assign,tag,live] using sig.2
      by_cases even : j%2=0 <;> simp [step,atSub,code6,sign,d,even]
    refine ⟨6,le_rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [s6,d,live]
    · rw [s6];rfl
    · rw [s6];rfl
    · intro i off₁ off₂
      rw [s6]
      simp [d,minus,one,mid,b,a,Config.assign,Function.update_of_ne off₁,Function.update_of_ne off₂]
    · intro i hi
      rintro ⟨⟨r,h⟩,_⟩
      change P[(run P η c i).pc]?=some (.read r) at h
      interval_cases i
      · change P[c.pc]?=some (.read r) at h
        rw [entry,code0] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s1,apc,code1] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s2,bpc,code2] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s3] at h
        change P[pc+4]?=some (.read r) at h
        rw [code4] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s4] at h
        change P[pc+5]?=some (.read r) at h
        rw [code5] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s5] at h
        change P[pc+6]?=some (.read r) at h
        rw [code6] at h;exact Instr.noConfusion (Option.some.inj h)
    · intro i hi
      interval_cases i <;> first | rfl | (rw [s1];rfl) | (rw [s2];rfl) | (rw [s3];rfl) | (rw [s4];rfl) | (rw [s5];rfl) | (rw [s6];rfl)
  · let mid:={b with pc:=pc+3}
    let d:={b with pc:=exit}
    have s3 : run P η c 3=mid := by
      rw [show (3:ℕ)=2+1 by decide,oneTime,s2];simp [mid,step,bpc,code2,first,live]
    have s4 : run P η c 4=d := by
      rw [show (4:ℕ)=3+1 by decide,oneTime,s3];simp [d,mid,step,code3]
    refine ⟨4,by decide,?_,?_,?_,?_,?_,?_⟩
    · simp [s4,d,live]
    · rw [s4];rfl
    · rw [s4];rfl
    · intro i off₁ off₂
      rw [s4]
      simp [d,b,a,Config.assign,Function.update_of_ne off₁,Function.update_of_ne off₂]
    · intro i hi
      rintro ⟨⟨r,h⟩,_⟩
      change P[(run P η c i).pc]?=some (.read r) at h
      interval_cases i
      · change P[c.pc]?=some (.read r) at h
        rw [entry,code0] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s1,apc,code1] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s2,bpc,code2] at h;exact Instr.noConfusion (Option.some.inj h)
      · rw [s3] at h
        change P[pc+3]?=some (.read r) at h
        rw [code3] at h;exact Instr.noConfusion (Option.some.inj h)
    · intro i hi
      interval_cases i <;> first | rfl | (rw [s1];rfl) | (rw [s2];rfl) | (rw [s3];rfl) | (rw [s4];rfl)

set_option maxHeartbeats 1500000 in
private theorem next_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) :
    usedCells (step P ω s) ≤ usedCells s+1 := by
  have one (i : ℕ) (v : BitVec w) :
      usedCells (s.assign i v) ≤ usedCells s+1 := by
    refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
    intro j h
    by_cases e : j=i
    · simp [e]
    · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne e] using h
  have persist (t : Config w) (e : t.mem=s.mem) : usedCells t ≤ usedCells s+1 := by simp [usedCells,e]
  cases a : P[s.pc]? with
  | none => simpa [step,a] using persist s rfl
  | some op =>
    cases op <;> simp only [step,a]
    all_goals first | apply one | apply persist _ rfl | (split <;> first | apply one | exact persist _ rfl)

private theorem run_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    usedCells (run P ω s i) ≤ usedCells s+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [consecutive]
    change usedCells (step P ω _) ≤ _
    exact (next_cells P ω _).trans (by simpa only [Nat.cast_succ,←add_assoc] using add_le_add_left ih 1)

theorem solution : NativeQueryLevelRoute.Spec := by
  intro σ w f j H pc pairs exit P η c low room jFit hFit width wide fAt jAt hAt entry here
  let s:=observe c
  obtain ⟨u,prep,tag,ui,uo,heapU⟩:=prepareRun (cap σ) f j H s low room jFit hFit fAt jAt hAt
  have lock : prepare.room := by
    dsimp [prepare,fields,classify,FixedScaleController.setAll,Cmd.room,Expr.need]
    decide
  unfold NativeQueryLevelRoute.code at here
  have left := leftAt here
  have right := afterAt here
  rw [blen] at right
  obtain ⟨a,aBound,p₁,agree,early₁,peak₁⟩:=native_command_link prepare lock σ w wide s u 4 prep P η pc c entry left
    ⟨fun _ _=>rfl,rfl,rfl⟩
  let mid:=run P η c a
  have cell : (mid.mem 9).toNat=mark j H := (agree.mem 9 (.inl (by decide))).trans tag
  have digit : mid.mem 9=BitVec.ofNat w (mark j H) := by
    apply BitVec.eq_of_toNat_eq
    rw [cell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have wSmall : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) width
    unfold mark
    split <;> omega
  obtain ⟨b,bBound,p₂,di,doo,heapD,early₂,coin₂⟩:=rawRoute (j:=j) (H:=H) P η mid (pc+prepare.emit.size)
    pairs exit width p₁ right digit
  let d:=run P η mid b
  have total : run P η c (a+b)=d := consecutive P η c a b
  refine ⟨a+b,Nat.add_le_add aBound bBound,?_,?_,?_,?_,?_,?_⟩
  · rw [total]
    exact p₂
  · rw [total]
    exact di.trans (agree.input.trans ui)
  · rw [total]
    exact doo.trans (agree.output.trans uo)
  · intro i loc kept
    rw [total]
    simp only [regs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at kept
    exact (heapD _ kept.2.2.2.1 kept.2.2.2.2).trans (BitVec.eq_of_toNat_eq
      ((agree.mem i loc).trans (heapU _ (by simp [kept.1,kept.2.1,kept.2.2.1]))))
  · intro i small
    by_cases earlier : i<a
    · exact (early₁ i earlier).2.2
    · rw [show i=a+(i-a) by omega,consecutive];exact early₂ _ (by omega)
  · intro i small
    refine ⟨?_,(run_cells P η c i).trans (add_le_add_right (ENat.natCast_le_natCast.mpr small) _)⟩
    by_cases earlier : i≤a
    · exact (peak₁ _ earlier).1
    · rw [show i=a+(i-a) by omega,consecutive];exact (coin₂ _ (by omega)).trans (peak₁ _ le_rfl).1
