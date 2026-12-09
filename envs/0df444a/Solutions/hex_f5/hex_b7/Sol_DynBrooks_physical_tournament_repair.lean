-- Prove2me | solution 1 for DynBrooks.physical_tournament_repair
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:17:42.334991+00:00
-- url     : https://prove2.me/submissions/9acd3e9d-0d1b-4841-9cdd-43172e30c4de

import Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM

open DynBrooks DynApproxIdx.Main

private def wordMax {w} (a b : BitVec w) : BitVec w :=
  let q := a/(b+1)
  b ^^^ ((a ^^^ b) &&& (0-(q/q)))

private theorem wordMax_correct {w} (hw : 0 < w) (a b : BitVec w) :
    wordMax a b = if b.toNat < a.toNat then a else b := by
  have ba := b.toNat_lt_twoPow_of_le le_rfl
  have aa := a.toNat_lt_twoPow_of_le le_rfl
  have formula : (b+1).toNat = (b.toNat+1)%2^w := by simp [BitVec.toNat_add,BitVec.toNat_one hw]
  by_cases alt : b.toNat < a.toNat
  · have succLt : b.toNat+1 < 2^w := by omega
    rw [Nat.mod_eq_of_lt succLt] at formula
    have qpos : a/(b+1) ≠ 0 := by
      apply BitVec.udiv_ne_zero_iff_ne_zero_and_le.mpr
      refine ⟨?_,?_⟩
      · intro he
        rw [he,BitVec.toNat_zero] at formula
        omega
      · change (b+1).toNat ≤ a.toNat
        omega
    let q := a/(b+1)
    have quo : q/q=1 := by
      rw [BitVec.udiv_self]
      have h : (q == 0#w) = false := beq_eq_false_iff_ne.mpr qpos
      rw [h]
      rfl
    change b ^^^ ((a ^^^ b) &&& (0-(q/q))) = _
    have mask : (0 : BitVec w)-1 = BitVec.allOnes w :=
      (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
    rw [quo,if_pos alt,mask,BitVec.and_allOnes]
    rw [BitVec.xor_comm a b,←BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · have zero : a/(b+1) = 0 := by
      apply BitVec.udiv_eq_zero_iff_eq_zero_or_lt.mpr
      by_cases last : b.toNat+1 = 2^w
      · left
        apply BitVec.eq_of_toNat_eq
        rw [formula,last,Nat.mod_self,BitVec.toNat_zero]
      · right
        change a.toNat < (b+1).toNat
        rw [formula,Nat.mod_eq_of_lt (by omega)]
        omega
    unfold wordMax
    rw [if_neg alt,zero]
    simp

private theorem max_not {w i j : ℕ} (hw : 0 < w) (hi : i < 2^w) (hj : j < 2^w) :
    wordMax (~~~BitVec.ofNat w i) (~~~BitVec.ofNat w j) = ~~~BitVec.ofNat w (min i j) := by
  rw [wordMax_correct hw]
  simp only [BitVec.toNat_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
  split <;> first | (rw [min_eq_left (by omega)]) | (rw [min_eq_right (by omega)])

private theorem word_max_zero {w} (hw : 0 < w) (x : BitVec w) : wordMax x 0 = x := by
  rw [wordMax_correct hw]
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp_all

private theorem combine_children {w n i : ℕ} (hw : 0 < w) (ipos : 0 < i) (ile : i≤n)
    (keys cache : ℕ → ℕ) (bounded : ∀j, 0 < j → j≤n → keys j < 2^w ∧ cache j < 2^w) :
    wordMax (wordMax (~~~BitVec.ofNat w (keys i)) (tournamentCacheWord w n cache (2*i)))
      (tournamentCacheWord w n cache (2*i+1)) =
      ~~~BitVec.ofNat w (bankNodeMin n keys cache i) := by
  have k := (bounded i ipos ile).1
  by_cases left : 2*i ≤ n <;> by_cases right : 2*i+1 ≤ n
  · have l := (bounded (2*i) (by omega) left).2
    have r := (bounded (2*i+1) (by omega) right).2
    simp only [tournamentCacheWord,if_pos left,if_pos right,bankNodeMin,max_not hw k l,
      max_not hw (lt_of_le_of_lt (min_le_left _ _) k) r,min_assoc]
  · have l := (bounded (2*i) (by omega) left).2
    simp only [tournamentCacheWord,if_pos left,if_neg right,bankNodeMin,max_not hw k l]
    rw [word_max_zero hw]
    simp [min_comm]
  · omega
  · simp only [tournamentCacheWord,if_neg left,if_neg right,bankNodeMin,min_self]
    rw [word_max_zero hw,word_max_zero hw]

private theorem advance {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b) = run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (t : ℕ) :
    run P ω s (t+1) = step P ω (run P ω s t) := Function.iterate_succ_apply' _ _ _

private def SameOutside {w} (c d : Config w) (S : Finset ℕ) : Prop :=
  ∀ a ∉ S, d.mem a = c.mem a

private theorem SameOutside.refl {w} (c : Config w) (S : Finset ℕ) : SameOutside c c S :=
  fun _ _ => rfl

private theorem SameOutside.assign {w} {c d : Config w} {S : Finset ℕ}
    (h : SameOutside c d S) (a : ℕ) (ha : a ∈ S) (v : BitVec w) : SameOutside c (d.assign a v) S := by
  intro i hi
  simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact hi ha : i≠a)] using h i hi

private theorem SameOutside.weaken {w} {c d : Config w} {S T : Finset ℕ} (h : SameOutside c d S)
    (ht : S ⊆ T) : SameOutside c d T := fun i hi => h i (fun q => hi (ht q))

private theorem memory_assign {w} (s : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (s.assign i v) ≤ usedCells s+1 := by
  let S := {j : ℕ | s.mem j ≠ 0}
  have sub : {j : ℕ | (s.assign i v).mem j ≠ 0} ⊆ insert i S := by
    intro j hj
    by_cases h : j=i
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hj)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem jump_space {w} (s : Config w) (pc : ℕ) :
    usedCells {s with pc:=pc} ≤ usedCells s+1 := by
  change usedCells s ≤ usedCells s+1
  simp

private def internalOp : Instr → Prop
  | .add .. | .sub .. | .mul .. | .udiv .. | .load .. | .store .. | .band .. |
    .bxor .. | .bltz .. | .jmp .. => True
  | _ => False

private theorem members (entry : ℕ) {inst : Instr} (h : inst ∈ tournamentRepairBlock entry) :
    internalOp inst := by
  simp [tournamentRepairBlock,wordMaxBlock] at h
  rcases h with h|h|h|h <;> rcases h with rfl|rfl|rfl|rest <;> try trivial
  all_goals repeat first | trivial | rcases rest with rfl|rest

private theorem internal_step {P : Program} {w} {ω : ℕ → BitVec w} (s : Config w)
    (inst : Instr) (ip : P[s.pc]?=some inst) (allowed : internalOp inst) :
    let v := step P ω s
    v.input=s.input ∧ v.output=s.output ∧ v.coinPos=s.coinPos ∧ usedCells v ≤ usedCells s+1 := by
  cases inst <;> simp only [internalOp] at allowed <;> try contradiction
  all_goals simp only [step,ip]
  all_goals try exact ⟨rfl,rfl,rfl,memory_assign s _ _⟩
  case jmp l => exact ⟨by trivial,by trivial,by trivial,jump_space s l⟩
  case bltz i l =>
    split <;> exact ⟨rfl,rfl,rfl,jump_space s _⟩

private theorem prefix_cost {P : Program} {w entry} {ω : ℕ → BitVec w} (c : Config w)
    (link : ∀ i < 29, P[entry+i]? = (tournamentRepairBlock entry)[i]?) (t : ℕ)
    (inside : ∀ z < t, entry ≤ (run P ω c z).pc ∧ (run P ω c z).pc < entry+29)
    (z : ℕ) (hz : z ≤ t) :
    let d := run P ω c z
    d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      usedCells d ≤ usedCells c+(z : ℕ∞) := by
  induction z with
  | zero => exact ⟨rfl,rfl,rfl,by simp [run]⟩
  | succ z ih =>
    obtain ⟨inp,out,coin,space⟩ := ih (by omega)
    have ⟨lo,up⟩ := inside z (by omega)
    let off := (run P ω c z).pc-entry
    have ho : off < 29 := by dsimp [off]; omega
    have pc : (run P ω c z).pc=entry+off := by dsimp [off]; omega
    have len : off < (tournamentRepairBlock entry).length := ho
    let inst := (tournamentRepairBlock entry)[off]
    have ip : P[(run P ω c z).pc]? = some inst := by rw [pc,link off ho,List.getElem?_eq_getElem len]
    have allowed := members entry (show inst ∈ _ from List.getElem_mem len)
    have effect := internal_step (ω:=ω) (run P ω c z) inst ip allowed
    rw [next]
    refine ⟨effect.1.trans inp,effect.2.1.trans out,effect.2.2.1.trans coin,
      effect.2.2.2.trans ?_⟩
    simpa [add_assoc] using add_le_add_left space 1

private theorem one_round {P : Program} {w entry} {ω : ℕ → BitVec w} (c : Config w)
    (link : ∀ i < 29, P[entry+i]? = (tournamentRepairBlock entry)[i]?)
    (i stride keyBase cacheBase : ℕ) (key left right : BitVec w) (hw : 2 ≤ w) (ipos : 0 < i)
    (isigned : i < 2^(w-1)) (hkb : 28 ≤ keyBase) (hcb : 28 ≤ cacheBase)
    (kw : keyBase+stride*i < 2^w) (cw : cacheBase+stride*(2*i+1) < 2^w)
    (hpc : c.pc=entry) (ri : c.mem 2=BitVec.ofNat w i) (one : c.mem 4=1)
    (rs : c.mem 8=BitVec.ofNat w stride) (rk : c.mem 12=BitVec.ofNat w keyBase)
    (ones : c.mem 14= ~~~(0:BitVec w)) (rc : c.mem 16=BitVec.ofNat w cacheBase)
    (two : c.mem 24=BitVec.ofNat w 2) (zero : c.mem 26=0)
    (rkey : c.mem (keyBase+stride*i)=key) (rleft : c.mem (cacheBase+stride*(2*i))=left)
    (rright : c.mem (cacheBase+stride*(2*i+1))=right) :
    let a := cacheBase+stride*i
    let d := run P ω c 29
    d.pc=entry ∧ d.mem 2=BitVec.ofNat w (i/2) ∧ d.mem a=wordMax (wordMax (~~~key) left) right ∧
    SameOutside c d (insert a repairTemps) ∧
    ∀ z < 29, (run P ω c z).pc=entry+z := by
  have complement : key ^^^ (~~~(0 : BitVec w)) = ~~~key := by
    change key ^^^ (~~~0#w) = ~~~key
    rw [BitVec.not_zero,BitVec.xor_allOnes]
  let F := c.mem 2 * c.mem 8
  let off := cacheBase+stride*i
  have large : 28 ≤ off := by dsimp [off]; omega
  have full : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) hw
  have iw : i < 2^w := isigned.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have before : c.mem 2 - c.mem 4=BitVec.ofNat w (i-1) := by
    rw [ri,one]
    exact BitVec.ofNat_sub_ofNat_of_le i 1 (by omega) (by omega)
  have nojump : (c.mem 2-c.mem 4).msb=false := by
    rw [before,BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp
    omega
  have readKey : (F+c.mem 12).toNat=keyBase+stride*i := by
    have e : F+c.mem 12 = BitVec.ofNat w (keyBase+stride*i) := by
      simp only [F,ri,rs,rk,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat]
      congr 1
      ring
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt kw]
  have readL : (F+F+c.mem 16).toNat=cacheBase+stride*(2*i) := by
    have e : F+F+c.mem 16 = BitVec.ofNat w (cacheBase+stride*(2*i)) := by
      simp only [F,ri,rs,rc,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat]
      congr 1
      ring
    have small : cacheBase+stride*(2*i) ≤ cacheBase+stride*(2*i+1) := by gcongr; omega
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small.trans_lt cw)]
  have readR : (F+F+c.mem 16+c.mem 8).toNat=cacheBase+stride*(2*i+1) := by
    have e : F+F+c.mem 16+c.mem 8 = BitVec.ofNat w (cacheBase+stride*(2*i+1)) := by
      simp only [F,ri,rs,rc,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat]
      congr 1
      ring
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cw]
  have readOff : (F+c.mem 16).toNat=off := by
    have e : F+c.mem 16 = BitVec.ofNat w off := by
      simp only [F,ri,rs,rc,off,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat]
      congr 1
      ring
    have small : off ≤ cacheBase+stride*(2*i+1) := by dsimp [off]; gcongr; omega
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small.trans_lt cw)]
  have divided : (c.mem 2)/(c.mem 24) = BitVec.ofNat w (i/2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ri,two,BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt iw,
      Nat.mod_eq_of_lt (by omega : 2 < 2^w),Nat.mod_eq_of_lt (by omega : i/2 < 2^w)]
  have aboveTemps {a : ℕ} (ha : 28 ≤ a) : a ∉ repairTemps := by simp [repairTemps]; omega
  let q1 := (~~~key)/(left+1)
  let mask1 := (0 : BitVec w)-(q1/q1)
  let bestLeft := wordMax (~~~key) left
  let q2 := bestLeft/(right+1)
  let mask2 := (0 : BitVec w)-(q2/q2)
  let bestBoth := wordMax bestLeft right
  have frame0 := SameOutside.refl c repairTemps
  have op0 : P[entry]? = some (.sub 0 2 4) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 0 (by decide)
  have op1 : P[entry+1]? = some (.bltz 0 (entry+29)) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 1 (by decide)
  have op2 : P[entry+2]? = some (.mul 6 2 8) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 2 (by decide)
  have op3 : P[entry+3]? = some (.add 10 6 12) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 3 (by decide)
  have op4 : P[entry+4]? = some (.load 10 10) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 4 (by decide)
  have op5 : P[entry+5]? = some (.bxor 10 10 14) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 5 (by decide)
  have op6 : P[entry+6]? = some (.add 0 6 6) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 6 (by decide)
  have op7 : P[entry+7]? = some (.add 0 0 16) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 7 (by decide)
  have op8 : P[entry+8]? = some (.load 18 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 8 (by decide)
  have op9 : P[entry+9]? = some (.add 0 0 8) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 9 (by decide)
  have op10 : P[entry+10]? = some (.load 20 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 10 (by decide)
  have op11 : P[entry+11]? = some (.add 0 18 4) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 11 (by decide)
  have op12 : P[entry+12]? = some (.udiv 0 10 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 12 (by decide)
  have op13 : P[entry+13]? = some (.udiv 0 0 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 13 (by decide)
  have op14 : P[entry+14]? = some (.sub 0 26 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 14 (by decide)
  have op15 : P[entry+15]? = some (.bxor 22 10 18) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 15 (by decide)
  have op16 : P[entry+16]? = some (.band 22 22 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 16 (by decide)
  have op17 : P[entry+17]? = some (.bxor 10 18 22) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 17 (by decide)
  have op18 : P[entry+18]? = some (.add 0 20 4) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 18 (by decide)
  have op19 : P[entry+19]? = some (.udiv 0 10 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 19 (by decide)
  have op20 : P[entry+20]? = some (.udiv 0 0 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 20 (by decide)
  have op21 : P[entry+21]? = some (.sub 0 26 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 21 (by decide)
  have op22 : P[entry+22]? = some (.bxor 22 10 20) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 22 (by decide)
  have op23 : P[entry+23]? = some (.band 22 22 0) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 23 (by decide)
  have op24 : P[entry+24]? = some (.bxor 10 20 22) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 24 (by decide)
  have op25 : P[entry+25]? = some (.add 0 6 16) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 25 (by decide)
  have op26 : P[entry+26]? = some (.store 0 10) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 26 (by decide)
  have op27 : P[entry+27]? = some (.udiv 2 2 24) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 27 (by decide)
  have op28 : P[entry+28]? = some (.jmp entry) := by
    simpa [tournamentRepairBlock,wordMaxBlock] using link 28 (by decide)

  let s1 := c.assign 0 (c.mem 2-c.mem 4)
  have p1 : s1.pc=entry+1 := by change c.pc+1 = _; rw [hpc]
  have frame1 : SameOutside c s1 repairTemps := frame0.assign 0 (by simp [repairTemps]) _
  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp only [step,hpc,op0]
    rfl
  let s2 := {s1 with pc:=entry+2}
  have p2 : s2.pc=entry+2 := rfl
  have frame2 : SameOutside c s2 repairTemps := frame1
  have r2 : run P ω c 2 = s2 := by
    rw [next c 1,r1]
    have v0 : s1.mem 0 = c.mem 2-c.mem 4 := by simp [s1,Config.assign]
    simp only [step,p1,op1,v0,nojump,Bool.false_eq_true,if_false]
    rfl
  let s3 := s2.assign 6 (F)
  have p3 : s3.pc=entry+3 := by change s2.pc+1 = _; rw [p2]
  have frame3 : SameOutside c s3 repairTemps := frame2.assign 6 (by simp [repairTemps]) _
  have r3 : run P ω c 3 = s3 := by
    rw [next c 2,r2]
    have v2 : s2.mem 2 = c.mem 2 := by simp [s2,s1,Config.assign]
    have v8 : s2.mem 8 = c.mem 8 := frame2 _ (by simp [repairTemps])
    simp only [step,p2,op2,v2,v8]
    rfl
  let s4 := s3.assign 10 (F+c.mem 12)
  have p4 : s4.pc=entry+4 := by change s3.pc+1 = _; rw [p3]
  have frame4 : SameOutside c s4 repairTemps := frame3.assign 10 (by simp [repairTemps]) _
  have r4 : run P ω c 4 = s4 := by
    rw [next c 3,r3]
    have v6 : s3.mem 6 = F := by simp [s3,Config.assign]
    have v12 : s3.mem 12 = c.mem 12 := frame3 _ (by simp [repairTemps])
    simp only [step,p3,op3,v6,v12]
    rfl
  let s5 := s4.assign 10 (key)
  have p5 : s5.pc=entry+5 := by change s4.pc+1 = _; rw [p4]
  have frame5 : SameOutside c s5 repairTemps := frame4.assign 10 (by simp [repairTemps]) _
  have r5 : run P ω c 5 = s5 := by
    rw [next c 4,r4]
    have v10 : s4.mem 10 = F+c.mem 12 := by simp [s4,Config.assign]
    have readData : s4.mem (keyBase+stride*i) = key :=
      (frame4 _ (aboveTemps (by omega))).trans rkey
    simp only [step,p4,op4,v10,readKey,readData]
    rfl
  let s6 := s5.assign 10 (~~~key)
  have p6 : s6.pc=entry+6 := by change s5.pc+1 = _; rw [p5]
  have frame6 : SameOutside c s6 repairTemps := frame5.assign 10 (by simp [repairTemps]) _
  have r6 : run P ω c 6 = s6 := by
    rw [next c 5,r5]
    have v10 : s5.mem 10 = key := by simp [s5,Config.assign]
    have v14 : s5.mem 14 = c.mem 14 := frame5 _ (by simp [repairTemps])
    simp only [step,p5,op5,v10,v14,ones,complement]
    rfl
  let s7 := s6.assign 0 (F+F)
  have p7 : s7.pc=entry+7 := by change s6.pc+1 = _; rw [p6]
  have frame7 : SameOutside c s7 repairTemps := frame6.assign 0 (by simp [repairTemps]) _
  have r7 : run P ω c 7 = s7 := by
    rw [next c 6,r6]
    have v6 : s6.mem 6 = F := by simp [s6,s5,s4,s3,Config.assign]
    simp only [step,p6,op6,v6]
    rfl
  let s8 := s7.assign 0 (F+F+c.mem 16)
  have p8 : s8.pc=entry+8 := by change s7.pc+1 = _; rw [p7]
  have frame8 : SameOutside c s8 repairTemps := frame7.assign 0 (by simp [repairTemps]) _
  have r8 : run P ω c 8 = s8 := by
    rw [next c 7,r7]
    have v0 : s7.mem 0 = F+F := by simp [s7,Config.assign]
    have v16 : s7.mem 16 = c.mem 16 := frame7 _ (by simp [repairTemps])
    simp only [step,p7,op7,v0,v16]
    rfl
  let s9 := s8.assign 18 (left)
  have p9 : s9.pc=entry+9 := by change s8.pc+1 = _; rw [p8]
  have frame9 : SameOutside c s9 repairTemps := frame8.assign 18 (by simp [repairTemps]) _
  have r9 : run P ω c 9 = s9 := by
    rw [next c 8,r8]
    have v0 : s8.mem 0 = F+F+c.mem 16 := by simp [s8,Config.assign]
    have readData : s8.mem (cacheBase+stride*(2*i)) = left :=
      (frame8 _ (aboveTemps (by omega))).trans rleft
    simp only [step,p8,op8,v0,readL,readData]
    rfl
  let s10 := s9.assign 0 (F+F+c.mem 16+c.mem 8)
  have p10 : s10.pc=entry+10 := by change s9.pc+1 = _; rw [p9]
  have frame10 : SameOutside c s10 repairTemps := frame9.assign 0 (by simp [repairTemps]) _
  have r10 : run P ω c 10 = s10 := by
    rw [next c 9,r9]
    have v0 : s9.mem 0 = F+F+c.mem 16 := by simp [s9,s8,Config.assign]
    have v8 : s9.mem 8 = c.mem 8 := frame9 _ (by simp [repairTemps])
    simp only [step,p9,op9,v0,v8]
    rfl
  let s11 := s10.assign 20 (right)
  have p11 : s11.pc=entry+11 := by change s10.pc+1 = _; rw [p10]
  have frame11 : SameOutside c s11 repairTemps := frame10.assign 20 (by simp [repairTemps]) _
  have r11 : run P ω c 11 = s11 := by
    rw [next c 10,r10]
    have v0 : s10.mem 0 = F+F+c.mem 16+c.mem 8 := by simp [s10,Config.assign]
    have readData : s10.mem (cacheBase+stride*(2*i+1)) = right :=
      (frame10 _ (aboveTemps (by omega))).trans rright
    simp only [step,p10,op10,v0,readR,readData]
    rfl
  let s12 := s11.assign 0 (left+1)
  have p12 : s12.pc=entry+12 := by change s11.pc+1 = _; rw [p11]
  have frame12 : SameOutside c s12 repairTemps := frame11.assign 0 (by simp [repairTemps]) _
  have r12 : run P ω c 12 = s12 := by
    rw [next c 11,r11]
    have v18 : s11.mem 18 = left := by simp [s11,s10,s9,Config.assign]
    have v4 : s11.mem 4 = c.mem 4 := frame11 _ (by simp [repairTemps])
    simp only [step,p11,op11,v18,v4,one]
    rfl
  let s13 := s12.assign 0 (q1)
  have p13 : s13.pc=entry+13 := by change s12.pc+1 = _; rw [p12]
  have frame13 : SameOutside c s13 repairTemps := frame12.assign 0 (by simp [repairTemps]) _
  have r13 : run P ω c 13 = s13 := by
    rw [next c 12,r12]
    have v10 : s12.mem 10 = ~~~key := by simp [s12,s11,s10,s9,s8,s7,s6,Config.assign]
    have v0 : s12.mem 0 = left+1 := by simp [s12,Config.assign]
    simp only [step,p12,op12,v10,v0,BitVec.udiv_eq]
    rfl
  let s14 := s13.assign 0 (q1/q1)
  have p14 : s14.pc=entry+14 := by change s13.pc+1 = _; rw [p13]
  have frame14 : SameOutside c s14 repairTemps := frame13.assign 0 (by simp [repairTemps]) _
  have r14 : run P ω c 14 = s14 := by
    rw [next c 13,r13]
    have v0 : s13.mem 0 = q1 := by simp [s13,Config.assign]
    simp only [step,p13,op13,v0,BitVec.udiv_eq]
    rfl
  let s15 := s14.assign 0 (mask1)
  have p15 : s15.pc=entry+15 := by change s14.pc+1 = _; rw [p14]
  have frame15 : SameOutside c s15 repairTemps := frame14.assign 0 (by simp [repairTemps]) _
  have r15 : run P ω c 15 = s15 := by
    rw [next c 14,r14]
    have v26 : s14.mem 26 = c.mem 26 := frame14 _ (by simp [repairTemps])
    have v0 : s14.mem 0 = q1/q1 := by simp [s14,Config.assign]
    simp only [step,p14,op14,v26,v0,zero]
    rfl
  let s16 := s15.assign 22 ((~~~key) ^^^ left)
  have p16 : s16.pc=entry+16 := by change s15.pc+1 = _; rw [p15]
  have frame16 : SameOutside c s16 repairTemps := frame15.assign 22 (by simp [repairTemps]) _
  have r16 : run P ω c 16 = s16 := by
    rw [next c 15,r15]
    have v10 : s15.mem 10 = ~~~key := by simp [s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,Config.assign]
    have v18 : s15.mem 18 = left := by simp [s15,s14,s13,s12,s11,s10,s9,Config.assign]
    simp only [step,p15,op15,v10,v18]
    rfl
  let s17 := s16.assign 22 (((~~~key) ^^^ left) &&& mask1)
  have p17 : s17.pc=entry+17 := by change s16.pc+1 = _; rw [p16]
  have frame17 : SameOutside c s17 repairTemps := frame16.assign 22 (by simp [repairTemps]) _
  have r17 : run P ω c 17 = s17 := by
    rw [next c 16,r16]
    have v22 : s16.mem 22 = (~~~key) ^^^ left := by simp [s16,Config.assign]
    have v0 : s16.mem 0 = mask1 := by simp [s16,s15,Config.assign]
    simp only [step,p16,op16,v22,v0]
    rfl
  let s18 := s17.assign 10 (bestLeft)
  have p18 : s18.pc=entry+18 := by change s17.pc+1 = _; rw [p17]
  have frame18 : SameOutside c s18 repairTemps := frame17.assign 10 (by simp [repairTemps]) _
  have r18 : run P ω c 18 = s18 := by
    rw [next c 17,r17]
    have v18 : s17.mem 18 = left := by simp [s17,s16,s15,s14,s13,s12,s11,s10,s9,Config.assign]
    have v22 : s17.mem 22 = ((~~~key) ^^^ left) &&& mask1 := by simp [s17,Config.assign]
    simp only [step,p17,op17,v18,v22]
    rfl
  let s19 := s18.assign 0 (right+1)
  have p19 : s19.pc=entry+19 := by change s18.pc+1 = _; rw [p18]
  have frame19 : SameOutside c s19 repairTemps := frame18.assign 0 (by simp [repairTemps]) _
  have r19 : run P ω c 19 = s19 := by
    rw [next c 18,r18]
    have v20 : s18.mem 20 = right := by simp [s18,s17,s16,s15,s14,s13,s12,s11,Config.assign]
    have v4 : s18.mem 4 = c.mem 4 := frame18 _ (by simp [repairTemps])
    simp only [step,p18,op18,v20,v4,one]
    rfl
  let s20 := s19.assign 0 (q2)
  have p20 : s20.pc=entry+20 := by change s19.pc+1 = _; rw [p19]
  have frame20 : SameOutside c s20 repairTemps := frame19.assign 0 (by simp [repairTemps]) _
  have r20 : run P ω c 20 = s20 := by
    rw [next c 19,r19]
    have v10 : s19.mem 10 = bestLeft := by simp [s19,s18,Config.assign]
    have v0 : s19.mem 0 = right+1 := by simp [s19,Config.assign]
    simp only [step,p19,op19,v10,v0,BitVec.udiv_eq]
    rfl
  let s21 := s20.assign 0 (q2/q2)
  have p21 : s21.pc=entry+21 := by change s20.pc+1 = _; rw [p20]
  have frame21 : SameOutside c s21 repairTemps := frame20.assign 0 (by simp [repairTemps]) _
  have r21 : run P ω c 21 = s21 := by
    rw [next c 20,r20]
    have v0 : s20.mem 0 = q2 := by simp [s20,Config.assign]
    simp only [step,p20,op20,v0,BitVec.udiv_eq]
    rfl
  let s22 := s21.assign 0 (mask2)
  have p22 : s22.pc=entry+22 := by change s21.pc+1 = _; rw [p21]
  have frame22 : SameOutside c s22 repairTemps := frame21.assign 0 (by simp [repairTemps]) _
  have r22 : run P ω c 22 = s22 := by
    rw [next c 21,r21]
    have v26 : s21.mem 26 = c.mem 26 := frame21 _ (by simp [repairTemps])
    have v0 : s21.mem 0 = q2/q2 := by simp [s21,Config.assign]
    simp only [step,p21,op21,v26,v0,zero]
    rfl
  let s23 := s22.assign 22 ((bestLeft) ^^^ right)
  have p23 : s23.pc=entry+23 := by change s22.pc+1 = _; rw [p22]
  have frame23 : SameOutside c s23 repairTemps := frame22.assign 22 (by simp [repairTemps]) _
  have r23 : run P ω c 23 = s23 := by
    rw [next c 22,r22]
    have v10 : s22.mem 10 = bestLeft := by simp [s22,s21,s20,s19,s18,Config.assign]
    have v20 : s22.mem 20 = right := by simp [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,Config.assign]
    simp only [step,p22,op22,v10,v20]
    rfl
  let s24 := s23.assign 22 (((bestLeft) ^^^ right) &&& mask2)
  have p24 : s24.pc=entry+24 := by change s23.pc+1 = _; rw [p23]
  have frame24 : SameOutside c s24 repairTemps := frame23.assign 22 (by simp [repairTemps]) _
  have r24 : run P ω c 24 = s24 := by
    rw [next c 23,r23]
    have v22 : s23.mem 22 = (bestLeft) ^^^ right := by simp [s23,Config.assign]
    have v0 : s23.mem 0 = mask2 := by simp [s23,s22,Config.assign]
    simp only [step,p23,op23,v22,v0]
    rfl
  let s25 := s24.assign 10 (bestBoth)
  have p25 : s25.pc=entry+25 := by change s24.pc+1 = _; rw [p24]
  have frame25 : SameOutside c s25 repairTemps := frame24.assign 10 (by simp [repairTemps]) _
  have r25 : run P ω c 25 = s25 := by
    rw [next c 24,r24]
    have v20 : s24.mem 20 = right := by simp [s24,s23,s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,Config.assign]
    have v22 : s24.mem 22 = ((bestLeft) ^^^ right) &&& mask2 := by simp [s24,Config.assign]
    simp only [step,p24,op24,v20,v22]
    rfl
  let s26 := s25.assign 0 (F+c.mem 16)
  have p26 : s26.pc=entry+26 := by change s25.pc+1 = _; rw [p25]
  have frame26 : SameOutside c s26 repairTemps := frame25.assign 0 (by simp [repairTemps]) _
  have r26 : run P ω c 26 = s26 := by
    rw [next c 25,r25]
    have v6 : s25.mem 6 = F := by simp [s25,s24,s23,s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,Config.assign]
    have v16 : s25.mem 16 = c.mem 16 := frame25 _ (by simp [repairTemps])
    simp only [step,p25,op25,v6,v16]
    rfl
  let s27 := s26.assign off (bestBoth)
  have p27 : s27.pc=entry+27 := by change s26.pc+1 = _; rw [p26]
  have frame27 : SameOutside c s27 (insert off repairTemps) := (frame26.weaken (Finset.subset_insert _ _)).assign off (by simp) _
  have r27 : run P ω c 27 = s27 := by
    rw [next c 26,r26]
    have v0 : s26.mem 0 = F+c.mem 16 := by simp [s26,Config.assign]
    have v10 : s26.mem 10 = bestBoth := by simp [s26,s25,Config.assign]
    simp only [step,p26,op26,v0,v10,readOff]
    rfl
  let s28 := s27.assign 2 (BitVec.ofNat w (i/2))
  have p28 : s28.pc=entry+28 := by change s27.pc+1 = _; rw [p27]
  have frame28 : SameOutside c s28 (insert off repairTemps) := frame27.assign 2 (by simp [repairTemps]) _
  have r28 : run P ω c 28 = s28 := by
    rw [next c 27,r27]
    have v2 : s27.mem 2 = c.mem 2 := by simp [s27,s26,s25,s24,s23,s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign,Function.update_of_ne (by omega : 2≠off)]
    have v24 : s27.mem 24 = c.mem 24 := frame27 _ (by simp [repairTemps,show 24≠off by omega])
    simp only [step,p27,op27,v2,v24,divided,BitVec.udiv_eq]
    rfl
  let s29 := {s28 with pc:=entry}
  have p29 : s29.pc=entry := rfl
  have frame29 : SameOutside c s29 (insert off repairTemps) := frame28
  have r29 : run P ω c 29 = s29 := by
    rw [next c 28,r28]
    simp only [step,p28,op28]
    rfl
  dsimp only
  rw [r29]
  refine ⟨p29,?_,?_,frame29,?_⟩
  · simp [s29,s28,Config.assign]
  · change s29.mem off = bestBoth
    simp [s29,s28,s27,Config.assign,Function.update_of_ne (by omega : off≠2)]
  · intro j hj
    interval_cases j
    · exact hpc
    · rw [r1]; exact p1
    · rw [r2]
    · rw [r3]; exact p3
    · rw [r4]; exact p4
    · rw [r5]; exact p5
    · rw [r6]; exact p6
    · rw [r7]; exact p7
    · rw [r8]; exact p8
    · rw [r9]; exact p9
    · rw [r10]; exact p10
    · rw [r11]; exact p11
    · rw [r12]; exact p12
    · rw [r13]; exact p13
    · rw [r14]; exact p14
    · rw [r15]; exact p15
    · rw [r16]; exact p16
    · rw [r17]; exact p17
    · rw [r18]; exact p18
    · rw [r19]; exact p19
    · rw [r20]; exact p20
    · rw [r21]; exact p21
    · rw [r22]; exact p22
    · rw [r23]; exact p23
    · rw [r24]; exact p24
    · rw [r25]; exact p25
    · rw [r26]; exact p26
    · rw [r27]; exact p27
    · rw [r28]; exact p28

private theorem loop {P : Program} {w entry} {ω : ℕ → BitVec w}
    (link : ∀ i < 29, P[entry+i]? = (tournamentRepairBlock entry)[i]?)
    (n i keyBase cacheBase stride : ℕ) (keys cache : ℕ → ℕ) (c : Config w)
    (hw : 2 ≤ w) (ile : i ≤ n) (signed : n < 2^(w-1)) (pos : 0 < stride)
    (kb : 28 ≤ keyBase) (cb : 28 ≤ cacheBase)
    (kw : keyBase+stride*n < 2^w) (cw : cacheBase+stride*(2*n+1) < 2^w)
    (apart : ∀ x y, keyBase+stride*x ≠ cacheBase+stride*y)
    (hpc : c.pc = entry) (ri : c.mem 2 = BitVec.ofNat w i) (one : c.mem 4 = 1)
    (rs : c.mem 8 = BitVec.ofNat w stride) (rk : c.mem 12 = BitVec.ofNat w keyBase)
    (ones : c.mem 14 = ~~~(0 : BitVec w)) (rc : c.mem 16 = BitVec.ofNat w cacheBase)
    (two : c.mem 24 = BitVec.ofNat w 2) (zero : c.mem 26 = 0)
    (keyView : ∀ j, 0 < j → j ≤ n → keys j < 2^w ∧ cache j < 2^w ∧
      c.mem (keyBase+stride*j) = BitVec.ofNat w (keys j))
    (cacheView : ∀ j, 0 < j → c.mem (cacheBase+stride*j) = tournamentCacheWord w n cache j) :
    let t := 29*(tournamentPath i).length+2
    let d := run P ω c t
    d.pc = entry+29 ∧ d.mem 2 = 0 ∧
    (∀ j, 0 < j → d.mem (cacheBase+stride*j) =
      tournamentCacheWord w n (refreshTournament n keys cache i) j) ∧
    (∀ a, a ∉ repairTemps → (∀ j ∈ tournamentPath i, a ≠ cacheBase+stride*j) →
      d.mem a = c.mem a) ∧
    ∀ z < t, entry ≤ (run P ω c z).pc ∧ (run P ω c z).pc < entry+29 := by
  induction i using Nat.strong_induction_on generalizing c cache with
  | h i ih =>
    by_cases stopped : i=0
    · subst i
      have op0 : P[entry]?=some (.sub 0 2 4) := by simpa [tournamentRepairBlock] using link 0 (by decide)
      have op1 : P[entry+1]?=some (.bltz 0 (entry+29)) := by simpa [tournamentRepairBlock] using link 1 (by decide)
      let s1 := c.assign 0 (BitVec.allOnes w)
      let s2 := {s1 with pc:=entry+29}
      have r1 : run P ω c 1 = s1 := by
        change step P ω c = _
        have val : c.mem 2 - c.mem 4 = BitVec.allOnes w := by
          rw [ri,one]
          exact (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
        simp [step,hpc,op0,val,s1]
      have r2 : run P ω c 2 = s2 := by
        rw [next c 1,r1]
        have pc : s1.pc=entry+1 := by simp [s1,Config.assign,hpc]
        have high : (s1.mem 0).msb = true := by
          simp [s1,Config.assign,BitVec.msb_allOnes (w:=w) (by omega)]
        simp [step,pc,op1,high,s2]
      have p0 : tournamentPath 0=[] := by rw [tournamentPath,dif_pos rfl]
      simp only [p0,List.length_nil,Nat.mul_zero,Nat.zero_add,r2,refreshTournament,List.foldl_nil]
      refine ⟨rfl,?_,?_,?_,?_⟩
      · simpa [s2,s1,Config.assign] using ri
      · intro j hj
        have large : 28 ≤ cacheBase+stride*j := by omega
        simpa [s2,s1,Config.assign,Function.update_of_ne (by omega : cacheBase+stride*j≠0)] using cacheView j hj
      · intro a htemp _
        have a0 : a≠0 := by intro eq; apply htemp; simp [repairTemps,eq]
        simp [s2,s1,Config.assign,Function.update_of_ne a0]
      · intro z hz
        interval_cases z
        · change entry ≤ c.pc ∧ c.pc < entry+29
          omega
        · rw [r1]
          simp [s1,Config.assign,hpc]
    · have hpos : 0 < i := by omega
      let fresh := Function.update cache i (bankNodeMin n keys cache i)
      let d := run P ω c 29
      let a := cacheBase+stride*i
      have newWord := combine_children (w:=w) (by omega) hpos ile keys cache
        (fun j hj hle => ⟨(keyView j hj hle).1,(keyView j hj hle).2.1⟩)
      obtain ⟨pc,index,field,frame,inside⟩ := one_round (ω:=ω) c link i stride keyBase cacheBase
        (BitVec.ofNat w (keys i)) (tournamentCacheWord w n cache (2*i))
        (tournamentCacheWord w n cache (2*i+1)) hw hpos (by omega) kb cb
        (lt_of_le_of_lt (by gcongr) kw) (lt_of_le_of_lt (by gcongr) cw)
        hpc ri one rs rk ones rc two zero (keyView i hpos ile).2.2
        (cacheView (2*i) (by omega)) (cacheView (2*i+1) (by omega))
      have old (j : ℕ) (h : j ∉ repairTemps) (ha : j≠a) : d.mem j = c.mem j :=
        frame j (by change j ∉ insert a repairTemps; simp [ha,h])
      have large : 28 ≤ a := by dsimp [a]; omega
      have ctl (j : ℕ) (h : j=4 ∨ j=8 ∨ j=12 ∨ j=14 ∨ j=16 ∨ j=24 ∨ j=26) :
          d.mem j=c.mem j := old j (by simp [repairTemps]; omega) (by omega)
      have keys' (j : ℕ) (hj : 0 < j) (hn : j ≤ n) :
          keys j < 2^w ∧ fresh j < 2^w ∧ d.mem (keyBase+stride*j)=BitVec.ofNat w (keys j) := by
        obtain ⟨boundK,boundC,hk⟩ := keyView j hj hn
        refine ⟨boundK,?_,(old _ (by simp [repairTemps]; omega) (apart j i)).trans hk⟩
        by_cases ji : j=i
        · subst j
          simp only [fresh,Function.update_self]
          exact (min_le_left _ _).trans_lt boundK
        · simpa [fresh,Function.update_of_ne ji] using boundC
      have caches' (j : ℕ) (hj : 0 < j) :
          d.mem (cacheBase+stride*j)=tournamentCacheWord w n fresh j := by
        by_cases ji : j=i
        · subst j
          simpa [tournamentCacheWord,ile,fresh] using field.trans newWord
        · have distinct : cacheBase+stride*j ≠ a := by
            dsimp [a]
            intro eq
            exact ji (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq))
          rw [old _ (by simp [repairTemps]; omega) distinct,cacheView j hj]
          simp [tournamentCacheWord,fresh,Function.update_of_ne ji]
      obtain ⟨exit,done,values,unchanged,inside'⟩ := ih (i/2) (by omega) fresh d (by omega)
        pc index ((ctl 4 (by simp)).trans one) ((ctl 8 (by simp)).trans rs)
        ((ctl 12 (by simp)).trans rk) ((ctl 14 (by simp)).trans ones)
        ((ctl 16 (by simp)).trans rc) ((ctl 24 (by simp)).trans two) ((ctl 26 (by simp)).trans zero)
        keys' caches'
      have path : tournamentPath i = i::tournamentPath (i/2) := by rw [tournamentPath,dif_neg stopped]
      have total : 29*(tournamentPath i).length+2 = 29+(29*(tournamentPath (i/2)).length+2) := by
        rw [path,List.length_cons]
        omega
      have sameRefresh : refreshTournament n keys cache i = refreshTournament n keys fresh (i/2) := by
        simp only [refreshTournament,path,List.foldl_cons,fresh]
      dsimp only
      rw [total,advance,sameRefresh]
      refine ⟨exit,done,values,?_,?_⟩
      · intro j temp others
        rw [path] at others
        exact (unchanged j temp (fun k hk => others k (List.mem_cons_of_mem _ hk))).trans
          (old j temp (others i (by simp)))
      · intro z hz
        by_cases first : z < 29
        · rw [inside z first]
          omega
        obtain ⟨u,rfl⟩ : ∃ u, z=29+u := ⟨z-29,by omega⟩
        rw [advance]
        exact inside' u (by omega)

theorem solution : TournamentRepairRAMSpec := by
  intro P entry link w ω c n i keyBase cacheBase stride keys cache hw ile hn pos kb cb
    kw cw apart pc ri one rs rk ones rc two zero keyView cacheView
  obtain ⟨exit,done,values,unchanged,inside⟩ := loop (ω:=ω) link n i keyBase cacheBase stride
    keys cache c hw ile hn pos kb cb kw cw apart pc ri one rs rk ones rc two zero keyView cacheView
  refine ⟨exit,done,values,unchanged,inside,?_⟩
  intro z hz
  obtain ⟨inp,out,coin,space⟩ := prefix_cost c link (29*(tournamentPath i).length+2) inside z hz
  refine ⟨inp,out,coin,space.trans ?_⟩
  gcongr
