-- Prove2me | solution 1 for DynApproxIdx.Main.direct_query_front
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:29:43.758102+00:00
-- url     : https://prove2.me/submissions/7bb20666-a05b-455d-8408-a00e2c95c0c0

import Theorems.hex_9a.hex_59.Thm_DynApproxIdx_Main_direct_query_stream
import Theorems.hex_45.hex_a0.Thm_DynApproxIdx_Main_boundary_query_positions
import Definitions.hex_d3.hex_3b.Def_DynApproxIdx_Main_DirectQueryFront

open DynApproxIdx.Main DynBrooks

private abbrev protectedReg (r : ℕ) := r=4 ∨ r=5 ∨ r=6 ∨ 10≤r
private def Frame {w : ℕ} (a b : Config w) : Prop :=
  b.coinPos=a.coinPos ∧ ∀ r, protectedReg r → b.mem r=a.mem r

private theorem reflFrame {w : ℕ} (c : Config w) : Frame c c := ⟨rfl,fun _ _ => rfl⟩
private theorem transFrame {w : ℕ} {a b d : Config w} (h : Frame a b) (g : Frame b d) : Frame a d :=
  ⟨g.1.trans h.1,fun r hreg => (g.2 r hreg).trans (h.2 r hreg)⟩
private theorem spaceFrame {w : ℕ} {a b : Config w} (h : Frame a b) : usedCells b ≤ usedCells a+10 := by
  let S := {r : ℕ | a.mem r≠0}
  have sub : {r : ℕ | b.mem r≠0} ⊆ S ∪ (↑(Finset.range 10) : Set ℕ) := by
    intro r hr
    by_cases small : r<10
    · exact Or.inr (Finset.mem_range.mpr small)
    · exact Or.inl (fun hz => hr ((h.2 r (Or.inr (Or.inr (Or.inr (by omega))))).trans hz))
  calc
    _ ≤ _ := Set.encard_mono sub
    _ ≤ S.encard + (↑(Finset.range 10) : Set ℕ).encard := Set.encard_union_le _ _
    _ = _ := by rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_range]; rfl

private structure Seg {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (n : ℕ) (b : Config w) : Prop where
  last : run R ω a n = b
  ready : ∀ t < n, ¬IsCompleted R (run R ω a t)
  frame : ∀ t ≤ n, Frame a (run R ω a t)

private theorem addRun {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (a : Config w) (t z : ℕ) :
    run R ω a (t+z) = run R ω (run R ω a t) z := by
  rw [Nat.add_comm t z,run,Function.iterate_add_apply]
  rfl

private theorem chain {w n m : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Seg R ω a n b) (g : Seg R ω b m c) : Seg R ω a (n+m) c := by
  refine ⟨by rw [addRun,h.last,g.last],?_,?_⟩
  · intro t ht
    by_cases e : t < n
    · exact h.ready _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      exact g.ready _ (by omega)
  · intro t ht
    by_cases e : t ≤ n
    · exact h.frame _ e
    · have eq : t = n+(t-n) := by omega
      rw [eq,addRun,h.last]
      have hframe := h.frame n le_rfl
      rw [h.last] at hframe
      exact transFrame hframe (g.frame _ (by omega))

private theorem tick {w : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (move : step R ω a = b) (ready : ¬IsCompleted R a) (frame : Frame a b) :
    Seg R ω a 1 b := by
  refine ⟨move,?_,?_⟩
  · intro t lt; have : t=0 := by omega
    subst t; exact ready
  · intro t ht; interval_cases t
    · exact reflFrame _
    · change Frame a (step R ω a)
      rw [move]; exact frame

private def permitted {w : ℕ} (a : Config w) : Instr → Prop
  | .read r => ¬protectedReg r ∧ a.input≠[]
  | .one r | .add r _ _ | .sub r _ _ | .band r _ _ => ¬protectedReg r
  | .bltz _ _ | .jmp _ => True
  | _ => False

private theorem atTick {w : ℕ} {R : Program} {ω : ℕ → BitVec w} {a b : Config w} {inst : Instr}
    (fetch : R[a.pc]?=some inst) (ok : permitted a inst) (move : step R ω a=b) :
    Seg R ω a 1 b := by
  apply tick move
  · cases inst <;> simp_all [permitted,IsCompleted]
  · rw [←move]
    have assign (r) (v : BitVec w) (h : ¬protectedReg r) : Frame a (a.assign r v) := by
      exact ⟨rfl,fun i hi => by
        have hn : i≠r := fun eq => h (eq ▸ hi)
        simp [Config.assign,Function.update_of_ne hn]⟩
    cases inst with
    | read r =>
      cases hi : a.input with
      | nil => exact False.elim (ok.2 hi)
      | cons x xs =>
        simp only [step,fetch,hi]
        exact assign r (BitVec.ofNat w x) ok.1
    | one _ | add _ _ _ | sub _ _ _ | band _ _ _ =>
      simp only [step,fetch]
      exact assign _ _ ok
    | bltz r l =>
      simp only [step,fetch]
      split <;> exact reflFrame a
    | jmp _ => simp only [step,fetch]; exact reflFrame a
    | _ => exact False.elim ok

private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

private theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega

private theorem headerPath {R : Program} {w : ℕ} (e res : ℕ)
    (block : ∀ i<26, R[e+i]?=(directHeader e res)[i]?) (ω : ℕ → BitVec w)
    (c : Config w) (k t m : ℕ) (payload : List ℕ) (κ : QKind)
    (hsmall : 6<2^(w-1)) (hm : m<2^(w-1)) (ht : t+k+1<2^(w-1))
    (hpc : c.pc=e) (h4 : c.mem 4=BitVec.ofNat w (2+κ.code))
    (h5 : c.mem 5=BitVec.ofNat w t) (h6 : c.mem 6=BitVec.ofNat w k)
    (hin : c.input=m::payload) :
    ∃ n≤26, ∃ d, Seg R ω c n d ∧ d.mem 0=BitVec.ofNat w m ∧ d.mem 2=1 ∧
      d.input=payload ∧ d.output=c.output ∧
      match directCount k t m κ with
      | none => d.pc=res
      | some q => d.pc=e+26 ∧ d.mem 1=BitVec.ofNat w q := by
  let v := BitVec.ofNat w
  let tag := 2+κ.code
  have tagMem : c.mem 4=v tag := h4
  have textMem : c.mem 5=v t := h5
  have kMem : c.mem 6=v k := h6
  have tagLt : tag≤5 := by cases κ <;> decide
  have bitLt : (tag &&& 1)≤1 := by cases κ <;> decide
  have smallWord : m < 2^w := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have countEq : directCount k t m κ =
      (if (tag<4 ∧ t < m) ∨ (¬ (tag<4) ∧ t+k < m) then some 0 else if k < m then none else
        some (if (tag &&& 1)<1 then 1 else if tag<4 then t-m+1 else t+1)) := by
    cases κ <;> by_cases x : t < m <;> by_cases y : t+k < m <;> by_cases z : k < m <;>
      simp [directCount,tag,QKind.code,x,y,z,show (m≤k) ↔ ¬ (k < m) from Nat.not_lt.symm]
  have signTag : (v tag-v 4).msb=decide (tag<4) := natSign _ _ (by omega) (by omega)
  have signText : (v t-v m).msb=decide (t < m) := natSign _ _ (by omega) hm
  have signEdit : (v (t+k)-v m).msb=decide (t+k < m) := natSign _ _ (by omega) hm
  have signK : (v k-v m).msb=decide (k < m) := natSign _ _ (by omega) hm
  have signOne : (v (tag &&& 1)-v 1).msb=decide ((tag &&& 1)<1) := natSign _ _ (by omega) (by omega)
  have readSafe : ¬protectedReg 0 ∧ c.input≠[] := ⟨by decide,by simp [hin]⟩
  have I0 : R[e]?=some (.read 0) := by simpa [directHeader] using block 0 (by decide)
  have I1 : R[(e+1)]?=some (.one 2) := by simpa [directHeader] using block 1 (by decide)
  have I2 : R[(e+2)]?=some (.add 8 2 2) := by simpa [directHeader] using block 2 (by decide)
  have I3 : R[(e+3)]?=some (.add 9 8 8) := by simpa [directHeader] using block 3 (by decide)
  have I4 : R[(e+4)]?=some (.sub 7 4 9) := by simpa [directHeader] using block 4 (by decide)
  have I5 : R[(e+5)]?=some (.bltz 7 (e+13)) := by simpa [directHeader] using block 5 (by decide)
  have I6 : R[(e+6)]?=some (.add 1 5 6) := by simpa [directHeader] using block 6 (by decide)
  have I7 : R[(e+7)]?=some (.sub 7 1 0) := by simpa [directHeader] using block 7 (by decide)
  have I8 : R[(e+8)]?=some (.bltz 7 (e+19)) := by simpa [directHeader] using block 8 (by decide)
  have I9 : R[(e+9)]?=some (.sub 7 6 0) := by simpa [directHeader] using block 9 (by decide)
  have I10 : R[(e+10)]?=some (.bltz 7 res) := by simpa [directHeader] using block 10 (by decide)
  have I11 : R[(e+11)]?=some (.add 1 5 2) := by simpa [directHeader] using block 11 (by decide)
  have I12 : R[(e+12)]?=some (.jmp (e+21)) := by simpa [directHeader] using block 12 (by decide)
  have I13 : R[(e+13)]?=some (.sub 1 5 0) := by simpa [directHeader] using block 13 (by decide)
  have I14 : R[(e+14)]?=some (.bltz 1 (e+19)) := by simpa [directHeader] using block 14 (by decide)
  have I15 : R[(e+15)]?=some (.sub 7 6 0) := by simpa [directHeader] using block 15 (by decide)
  have I16 : R[(e+16)]?=some (.bltz 7 res) := by simpa [directHeader] using block 16 (by decide)
  have I17 : R[(e+17)]?=some (.add 1 1 2) := by simpa [directHeader] using block 17 (by decide)
  have I18 : R[(e+18)]?=some (.jmp (e+21)) := by simpa [directHeader] using block 18 (by decide)
  have I19 : R[(e+19)]?=some (.sub 1 2 2) := by simpa [directHeader] using block 19 (by decide)
  have I20 : R[(e+20)]?=some (.jmp (e+26)) := by simpa [directHeader] using block 20 (by decide)
  have I21 : R[(e+21)]?=some (.band 7 4 2) := by simpa [directHeader] using block 21 (by decide)
  have I22 : R[(e+22)]?=some (.sub 7 7 2) := by simpa [directHeader] using block 22 (by decide)
  have I23 : R[(e+23)]?=some (.bltz 7 (e+25)) := by simpa [directHeader] using block 23 (by decide)
  have I24 : R[(e+24)]?=some (.jmp (e+26)) := by simpa [directHeader] using block 24 (by decide)
  have I25 : R[(e+25)]?=some (.one 1) := by simpa [directHeader] using block 25 (by decide)
  let x1 : Config w := {c.assign 0 (v m) with input:=payload,pc:=(e+1)}
  have f1 : R[c.pc]?=some (.read 0) := hpc.symm ▸ I0
  have move1 : Seg R ω c 1 x1 := by
    apply atTick f1 (readSafe)
    simp only [step,f1] ; simp [hin,x1,Config.assign,hpc] ; rfl
  have pc1 : x1.pc=(e+1) := rfl
  have s1 : Seg R ω c 1 x1 := move1
  let x2 : Config w := {x1.assign 2 (v 1) with pc:=(e+2)}
  have f2 : R[x1.pc]?=some (.one 2) := pc1.symm ▸ I1
  have move2 : Seg R ω x1 1 x2 := by
    apply atTick f2 (by change ¬protectedReg 2; decide)
    have regEq : (1 : BitVec w) = v 1 := by
      rfl
    simp only [step,f2] ; simp [regEq,x2,Config.assign,pc1,Nat.add_assoc]
  have pc2 : x2.pc=(e+2) := rfl
  have s2 : Seg R ω c 2 x2 := chain s1 move2
  let x3 : Config w := {x2.assign 8 (v 2) with pc:=(e+3)}
  have m3_2 : x2.mem 2=v 1 := by simp [x2,Config.assign]
  have f3 : R[x2.pc]?=some (.add 8 2 2) := pc2.symm ▸ I2
  have move3 : Seg R ω x2 1 x3 := by
    apply atTick f3 (by change ¬protectedReg 8; decide)
    have regEq : x2.mem 2 + x2.mem 2 = v 2 := by
      rw [m3_2]
      exact BitVec.ofNat_add_ofNat _ _
    simp only [step,f3] ; simp [regEq,x3,Config.assign,pc2,Nat.add_assoc]
  have pc3 : x3.pc=(e+3) := rfl
  have s3 : Seg R ω c 3 x3 := chain s2 move3
  let x4 : Config w := {x3.assign 9 (v 4) with pc:=(e+4)}
  have m4_8 : x3.mem 8=v 2 := by simp [x3,Config.assign]
  have f4 : R[x3.pc]?=some (.add 9 8 8) := pc3.symm ▸ I3
  have move4 : Seg R ω x3 1 x4 := by
    apply atTick f4 (by change ¬protectedReg 9; decide)
    have regEq : x3.mem 8 + x3.mem 8 = v 4 := by
      rw [m4_8]
      exact BitVec.ofNat_add_ofNat _ _
    simp only [step,f4] ; simp [regEq,x4,Config.assign,pc3,Nat.add_assoc]
  have pc4 : x4.pc=(e+4) := rfl
  have s4 : Seg R ω c 4 x4 := chain s3 move4
  let x5 : Config w := {x4.assign 7 (v tag-v 4) with pc:=(e+5)}
  have m5_4 : x4.mem 4=v tag := by simpa [x4,x3,x2,x1,Config.assign] using tagMem
  have m5_9 : x4.mem 9=v 4 := by simp [x4,Config.assign]
  have f5 : R[x4.pc]?=some (.sub 7 4 9) := pc4.symm ▸ I4
  have move5 : Seg R ω x4 1 x5 := by
    apply atTick f5 (by change ¬protectedReg 7; decide)
    have regEq : x4.mem 4 - x4.mem 9 = v tag-v 4 := by
      rw [m5_4,m5_9]
    simp only [step,f5] ; simp [regEq,x5,Config.assign,pc4,Nat.add_assoc]
  have pc5 : x5.pc=(e+5) := rfl
  have s5 : Seg R ω c 5 x5 := chain s4 move5
  by_cases hTag : tag<4
  ·
    let x6 : Config w := {x5 with pc:=(e+13)}
    have m6_7 : x5.mem 7=v tag-v 4 := by simp [x5,Config.assign]
    have f6 : R[x5.pc]?=some (.bltz 7 (e+13)) := pc5.symm ▸ I5
    have move6 : Seg R ω x5 1 x6 := by
      apply atTick f6 (by trivial)
      simp only [step,f6,m6_7,signTag] ; simp [hTag,x6]
    have pc6 : x6.pc=(e+13) := rfl
    have s6 : Seg R ω c 6 x6 := chain s5 move6
    let x7 : Config w := {x6.assign 1 (v t-v m) with pc:=(e+14)}
    have m7_5 : x6.mem 5=v t := by simpa [x6,x5,x4,x3,x2,x1,Config.assign] using textMem
    have m7_0 : x6.mem 0=v m := by simp [x6,x5,x4,x3,x2,x1,Config.assign]
    have f7 : R[x6.pc]?=some (.sub 1 5 0) := pc6.symm ▸ I13
    have move7 : Seg R ω x6 1 x7 := by
      apply atTick f7 (by change ¬protectedReg 1; decide)
      have regEq : x6.mem 5 - x6.mem 0 = v t-v m := by
        rw [m7_5,m7_0]
      simp only [step,f7] ; simp [regEq,x7,Config.assign,pc6,Nat.add_assoc]
    have pc7 : x7.pc=(e+14) := rfl
    have s7 : Seg R ω c 7 x7 := chain s6 move7
    by_cases hOver : t < m
    ·
      let x8 : Config w := {x7 with pc:=(e+19)}
      have m8_1 : x7.mem 1=v t-v m := by simp [x7,Config.assign]
      have f8 : R[x7.pc]?=some (.bltz 1 (e+19)) := pc7.symm ▸ I14
      have move8 : Seg R ω x7 1 x8 := by
        apply atTick f8 (by trivial)
        simp only [step,f8,m8_1,signText] ; simp [hOver,x8]
      have pc8 : x8.pc=(e+19) := rfl
      have s8 : Seg R ω c 8 x8 := chain s7 move8
      let x9 : Config w := {x8.assign 1 (v 0) with pc:=(e+20)}
      have m9_2 : x8.mem 2=v 1 := by simp [x8,x7,x6,x5,x4,x3,x2,Config.assign]
      have f9 : R[x8.pc]?=some (.sub 1 2 2) := pc8.symm ▸ I19
      have move9 : Seg R ω x8 1 x9 := by
        apply atTick f9 (by change ¬protectedReg 1; decide)
        have regEq : x8.mem 2 - x8.mem 2 = v 0 := by
          rw [m9_2]
          simp [v]
        simp only [step,f9] ; simp [x9,Config.assign,pc8,Nat.add_assoc] ; rfl
      have pc9 : x9.pc=(e+20) := rfl
      have s9 : Seg R ω c 9 x9 := chain s8 move9
      let x10 : Config w := {x9 with pc:=(e+26)}
      have f10 : R[x9.pc]?=some (.jmp (e+26)) := pc9.symm ▸ I20
      have move10 : Seg R ω x9 1 x10 := by
        apply atTick f10 (by trivial)
        simp only [step,f10] ; simp [x10]
      have pc10 : x10.pc=(e+26) := rfl
      have s10 : Seg R ω c 10 x10 := chain s9 move10
      refine ⟨10,by decide,x10,s10,?_,?_,?_,?_,?_⟩
      · simp [x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,Config.assign] ; rfl
      · simp [x10,x9,x8,x7,x6,x5,x4,x3,x2,Config.assign] ; rfl
      · rfl
      · rfl
      · rw [countEq]
        simp only [hTag,hOver,and_true,false_and,or_false,not_true_eq_false,if_true] 
        exact ⟨rfl,by simp [x10,x9,Config.assign] ; rfl⟩
    ·
      let x11 : Config w := {x7 with pc:=(e+15)}
      have m11_1 : x7.mem 1=v t-v m := by simp [x7,Config.assign]
      have f11 : R[x7.pc]?=some (.bltz 1 (e+19)) := pc7.symm ▸ I14
      have move11 : Seg R ω x7 1 x11 := by
        apply atTick f11 (by trivial)
        simp only [step,f11,m11_1,signText] ; simp [hOver,x11,pc7,Nat.add_assoc]
      have pc11 : x11.pc=(e+15) := rfl
      have s11 : Seg R ω c 8 x11 := chain s7 move11
      let x12 : Config w := {x11.assign 7 (v k-v m) with pc:=(e+16)}
      have m12_6 : x11.mem 6=v k := by simpa [x11,x7,x6,x5,x4,x3,x2,x1,Config.assign] using kMem
      have m12_0 : x11.mem 0=v m := by simp [x11,x7,x6,x5,x4,x3,x2,x1,Config.assign]
      have f12 : R[x11.pc]?=some (.sub 7 6 0) := pc11.symm ▸ I15
      have move12 : Seg R ω x11 1 x12 := by
        apply atTick f12 (by change ¬protectedReg 7; decide)
        have regEq : x11.mem 6 - x11.mem 0 = v k-v m := by
          rw [m12_6,m12_0]
        simp only [step,f12] ; simp [regEq,x12,Config.assign,pc11,Nat.add_assoc]
      have pc12 : x12.pc=(e+16) := rfl
      have s12 : Seg R ω c 9 x12 := chain s11 move12
      by_cases hK : k < m
      ·
        let x13 : Config w := {x12 with pc:=res}
        have m13_7 : x12.mem 7=v k-v m := by simp [x12,Config.assign]
        have f13 : R[x12.pc]?=some (.bltz 7 res) := pc12.symm ▸ I16
        have move13 : Seg R ω x12 1 x13 := by
          apply atTick f13 (by trivial)
          simp only [step,f13,m13_7,signK] ; simp [hK,x13]
        have pc13 : x13.pc=res := rfl
        have s13 : Seg R ω c 10 x13 := chain s12 move13
        refine ⟨10,by decide,x13,s13,?_,?_,?_,?_,?_⟩
        · simp [x13,x12,x11,x7,x6,x5,x4,x3,x2,x1,Config.assign] ; rfl
        · simp [x13,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign] ; rfl
        · rfl
        · rfl
        · rw [countEq]
          simp [hTag,hOver,hK,x13]
      ·
        let x14 : Config w := {x12 with pc:=(e+17)}
        have m14_7 : x12.mem 7=v k-v m := by simp [x12,Config.assign]
        have f14 : R[x12.pc]?=some (.bltz 7 res) := pc12.symm ▸ I16
        have move14 : Seg R ω x12 1 x14 := by
          apply atTick f14 (by trivial)
          simp only [step,f14,m14_7,signK] ; simp [hK,x14,pc12,Nat.add_assoc]
        have pc14 : x14.pc=(e+17) := rfl
        have s14 : Seg R ω c 10 x14 := chain s12 move14
        let x15 : Config w := {x14.assign 1 (v (t-m+1)) with pc:=(e+18)}
        have m15_1 : x14.mem 1=v t-v m := by simp [x14,x12,x11,x7,Config.assign]
        have m15_2 : x14.mem 2=v 1 := by simp [x14,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign]
        have f15 : R[x14.pc]?=some (.add 1 1 2) := pc14.symm ▸ I17
        have move15 : Seg R ω x14 1 x15 := by
          apply atTick f15 (by change ¬protectedReg 1; decide)
          have regEq : x14.mem 1 + x14.mem 2 = v (t-m+1) := by
            rw [m15_1,m15_2]
            rw [show v t-v m=v (t-m) from BitVec.ofNat_sub_ofNat_of_le _ _ smallWord (by omega)]
            exact BitVec.ofNat_add_ofNat _ _
          simp only [step,f15] ; simp [regEq,x15,Config.assign,pc14,Nat.add_assoc]
        have pc15 : x15.pc=(e+18) := rfl
        have s15 : Seg R ω c 11 x15 := chain s14 move15
        let x16 : Config w := {x15 with pc:=(e+21)}
        have f16 : R[x15.pc]?=some (.jmp (e+21)) := pc15.symm ▸ I18
        have move16 : Seg R ω x15 1 x16 := by
          apply atTick f16 (by trivial)
          simp only [step,f16] ; simp [x16]
        have pc16 : x16.pc=(e+21) := rfl
        have s16 : Seg R ω c 12 x16 := chain s15 move16
        let x17 : Config w := {x16.assign 7 (v (tag &&& 1)) with pc:=(e+22)}
        have m17_4 : x16.mem 4=v tag := by simpa [x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,x1,Config.assign] using tagMem
        have m17_2 : x16.mem 2=v 1 := by simp [x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign]
        have f17 : R[x16.pc]?=some (.band 7 4 2) := pc16.symm ▸ I21
        have move17 : Seg R ω x16 1 x17 := by
          apply atTick f17 (by change ¬protectedReg 7; decide)
          have regEq : x16.mem 4 &&& x16.mem 2 = v (tag &&& 1) := by
            rw [m17_4,m17_2]
            exact BitVec.ofNat_and.symm
          simp only [step,f17] ; simp [regEq,x17,Config.assign,pc16,Nat.add_assoc]
        have pc17 : x17.pc=(e+22) := rfl
        have s17 : Seg R ω c 13 x17 := chain s16 move17
        let x18 : Config w := {x17.assign 7 (v (tag &&& 1)-v 1) with pc:=(e+23)}
        have m18_7 : x17.mem 7=v (tag &&& 1) := by simp [x17,Config.assign]
        have m18_2 : x17.mem 2=v 1 := by simp [x17,x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign]
        have f18 : R[x17.pc]?=some (.sub 7 7 2) := pc17.symm ▸ I22
        have move18 : Seg R ω x17 1 x18 := by
          apply atTick f18 (by change ¬protectedReg 7; decide)
          have regEq : x17.mem 7 - x17.mem 2 = v (tag &&& 1)-v 1 := by
            rw [m18_7,m18_2]
          simp only [step,f18] ; simp [regEq,x18,Config.assign,pc17,Nat.add_assoc]
        have pc18 : x18.pc=(e+23) := rfl
        have s18 : Seg R ω c 14 x18 := chain s17 move18
        by_cases hOne : (tag &&& 1)<1
        ·
          let x19 : Config w := {x18 with pc:=(e+25)}
          have m19_7 : x18.mem 7=v (tag &&& 1)-v 1 := by simp [x18,Config.assign]
          have f19 : R[x18.pc]?=some (.bltz 7 (e+25)) := pc18.symm ▸ I23
          have move19 : Seg R ω x18 1 x19 := by
            apply atTick f19 (by trivial)
            simp only [step,f19,m19_7,signOne] ; simp [x19,pc18,Nat.add_assoc]
            all_goals have hbit := hOne; simp at hbit; omega
          have pc19 : x19.pc=(e+25) := rfl
          have s19 : Seg R ω c 15 x19 := chain s18 move19
          let x20 : Config w := {x19.assign 1 (v 1) with pc:=(e+26)}
          have f20 : R[x19.pc]?=some (.one 1) := pc19.symm ▸ I25
          have move20 : Seg R ω x19 1 x20 := by
            apply atTick f20 (by change ¬protectedReg 1; decide)
            have regEq : (1 : BitVec w) = v 1 := by
              rfl
            simp only [step,f20] ; simp [regEq,x20,Config.assign,pc19,Nat.add_assoc]
          have pc20 : x20.pc=(e+26) := rfl
          have s20 : Seg R ω c 16 x20 := chain s19 move20
          refine ⟨16,by decide,x20,s20,?_,?_,?_,?_,?_⟩
          · simp [x20,x19,x18,x17,x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,x1,Config.assign] ; rfl
          · simp [x20,x19,x18,x17,x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign] ; rfl
          · rfl
          · rfl
          · rw [countEq]
            simp only [hTag,hOver,hK,hOne,and_false,false_and,or_false,not_true_eq_false,if_true,if_false] 
            exact ⟨rfl,by simp [x20,Config.assign] ; rfl⟩
        ·
          let x21 : Config w := {x18 with pc:=(e+24)}
          have m21_7 : x18.mem 7=v (tag &&& 1)-v 1 := by simp [x18,Config.assign]
          have f21 : R[x18.pc]?=some (.bltz 7 (e+25)) := pc18.symm ▸ I23
          have move21 : Seg R ω x18 1 x21 := by
            apply atTick f21 (by trivial)
            simp only [step,f21,m21_7,signOne] ; simp [x21,pc18,Nat.add_assoc]
            all_goals have hbit := hOne; simp at hbit; omega
          have pc21 : x21.pc=(e+24) := rfl
          have s21 : Seg R ω c 15 x21 := chain s18 move21
          let x22 : Config w := {x21 with pc:=(e+26)}
          have f22 : R[x21.pc]?=some (.jmp (e+26)) := pc21.symm ▸ I24
          have move22 : Seg R ω x21 1 x22 := by
            apply atTick f22 (by trivial)
            simp only [step,f22] ; simp [x22]
          have pc22 : x22.pc=(e+26) := rfl
          have s22 : Seg R ω c 16 x22 := chain s21 move22
          refine ⟨16,by decide,x22,s22,?_,?_,?_,?_,?_⟩
          · simp [x22,x21,x18,x17,x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,x1,Config.assign] ; rfl
          · simp [x22,x21,x18,x17,x16,x15,x14,x12,x11,x7,x6,x5,x4,x3,x2,Config.assign] ; rfl
          · rfl
          · rfl
          · rw [countEq]
            simp only [hTag,hOver,hK,hOne,and_false,false_and,or_false,not_true_eq_false,if_true,if_false] 
            exact ⟨rfl,by simp [x22,x21,x18,x17,x16,x15,Config.assign] ; rfl⟩
  ·
    let x23 : Config w := {x5 with pc:=(e+6)}
    have m23_7 : x5.mem 7=v tag-v 4 := by simp [x5,Config.assign]
    have f23 : R[x5.pc]?=some (.bltz 7 (e+13)) := pc5.symm ▸ I5
    have move23 : Seg R ω x5 1 x23 := by
      apply atTick f23 (by trivial)
      simp only [step,f23,m23_7,signTag] ; simp [hTag,x23,pc5,Nat.add_assoc]
    have pc23 : x23.pc=(e+6) := rfl
    have s23 : Seg R ω c 6 x23 := chain s5 move23
    let x24 : Config w := {x23.assign 1 (v (t+k)) with pc:=(e+7)}
    have m24_5 : x23.mem 5=v t := by simpa [x23,x5,x4,x3,x2,x1,Config.assign] using textMem
    have m24_6 : x23.mem 6=v k := by simpa [x23,x5,x4,x3,x2,x1,Config.assign] using kMem
    have f24 : R[x23.pc]?=some (.add 1 5 6) := pc23.symm ▸ I6
    have move24 : Seg R ω x23 1 x24 := by
      apply atTick f24 (by change ¬protectedReg 1; decide)
      have regEq : x23.mem 5 + x23.mem 6 = v (t+k) := by
        rw [m24_5,m24_6]
        exact BitVec.ofNat_add_ofNat _ _
      simp only [step,f24] ; simp [regEq,x24,Config.assign,pc23,Nat.add_assoc]
    have pc24 : x24.pc=(e+7) := rfl
    have s24 : Seg R ω c 7 x24 := chain s23 move24
    let x25 : Config w := {x24.assign 7 (v (t+k)-v m) with pc:=(e+8)}
    have m25_1 : x24.mem 1=v (t+k) := by simp [x24,Config.assign]
    have m25_0 : x24.mem 0=v m := by simp [x24,x23,x5,x4,x3,x2,x1,Config.assign]
    have f25 : R[x24.pc]?=some (.sub 7 1 0) := pc24.symm ▸ I7
    have move25 : Seg R ω x24 1 x25 := by
      apply atTick f25 (by change ¬protectedReg 7; decide)
      have regEq : x24.mem 1 - x24.mem 0 = v (t+k)-v m := by
        rw [m25_1,m25_0]
      simp only [step,f25] ; simp [regEq,x25,Config.assign,pc24,Nat.add_assoc]
    have pc25 : x25.pc=(e+8) := rfl
    have s25 : Seg R ω c 8 x25 := chain s24 move25
    by_cases hOver : t+k < m
    ·
      let x26 : Config w := {x25 with pc:=(e+19)}
      have m26_7 : x25.mem 7=v (t+k)-v m := by simp [x25,Config.assign]
      have f26 : R[x25.pc]?=some (.bltz 7 (e+19)) := pc25.symm ▸ I8
      have move26 : Seg R ω x25 1 x26 := by
        apply atTick f26 (by trivial)
        simp only [step,f26,m26_7,signEdit] ; simp [hOver,x26]
      have pc26 : x26.pc=(e+19) := rfl
      have s26 : Seg R ω c 9 x26 := chain s25 move26
      let x27 : Config w := {x26.assign 1 (v 0) with pc:=(e+20)}
      have m27_2 : x26.mem 2=v 1 := by simp [x26,x25,x24,x23,x5,x4,x3,x2,Config.assign]
      have f27 : R[x26.pc]?=some (.sub 1 2 2) := pc26.symm ▸ I19
      have move27 : Seg R ω x26 1 x27 := by
        apply atTick f27 (by change ¬protectedReg 1; decide)
        have regEq : x26.mem 2 - x26.mem 2 = v 0 := by
          rw [m27_2]
          simp [v]
        simp only [step,f27] ; simp [x27,Config.assign,pc26,Nat.add_assoc] ; rfl
      have pc27 : x27.pc=(e+20) := rfl
      have s27 : Seg R ω c 10 x27 := chain s26 move27
      let x28 : Config w := {x27 with pc:=(e+26)}
      have f28 : R[x27.pc]?=some (.jmp (e+26)) := pc27.symm ▸ I20
      have move28 : Seg R ω x27 1 x28 := by
        apply atTick f28 (by trivial)
        simp only [step,f28] ; simp [x28]
      have pc28 : x28.pc=(e+26) := rfl
      have s28 : Seg R ω c 11 x28 := chain s27 move28
      refine ⟨11,by decide,x28,s28,?_,?_,?_,?_,?_⟩
      · simp [x28,x27,x26,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] ; rfl
      · simp [x28,x27,x26,x25,x24,x23,x5,x4,x3,x2,Config.assign] ; rfl
      · rfl
      · rfl
      · rw [countEq]
        simp only [hTag,hOver,and_true,false_and,or_true,not_false_eq_true,if_true,if_false] 
        exact ⟨rfl,by simp [x28,x27,Config.assign] ; rfl⟩
    ·
      let x29 : Config w := {x25 with pc:=(e+9)}
      have m29_7 : x25.mem 7=v (t+k)-v m := by simp [x25,Config.assign]
      have f29 : R[x25.pc]?=some (.bltz 7 (e+19)) := pc25.symm ▸ I8
      have move29 : Seg R ω x25 1 x29 := by
        apply atTick f29 (by trivial)
        simp only [step,f29,m29_7,signEdit] ; simp [hOver,x29,pc25,Nat.add_assoc]
      have pc29 : x29.pc=(e+9) := rfl
      have s29 : Seg R ω c 9 x29 := chain s25 move29
      let x30 : Config w := {x29.assign 7 (v k-v m) with pc:=(e+10)}
      have m30_6 : x29.mem 6=v k := by simpa [x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] using kMem
      have m30_0 : x29.mem 0=v m := by simp [x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign]
      have f30 : R[x29.pc]?=some (.sub 7 6 0) := pc29.symm ▸ I9
      have move30 : Seg R ω x29 1 x30 := by
        apply atTick f30 (by change ¬protectedReg 7; decide)
        have regEq : x29.mem 6 - x29.mem 0 = v k-v m := by
          rw [m30_6,m30_0]
        simp only [step,f30] ; simp [regEq,x30,Config.assign,pc29,Nat.add_assoc]
      have pc30 : x30.pc=(e+10) := rfl
      have s30 : Seg R ω c 10 x30 := chain s29 move30
      by_cases hK : k < m
      ·
        let x31 : Config w := {x30 with pc:=res}
        have m31_7 : x30.mem 7=v k-v m := by simp [x30,Config.assign]
        have f31 : R[x30.pc]?=some (.bltz 7 res) := pc30.symm ▸ I10
        have move31 : Seg R ω x30 1 x31 := by
          apply atTick f31 (by trivial)
          simp only [step,f31,m31_7,signK] ; simp [hK,x31]
        have pc31 : x31.pc=res := rfl
        have s31 : Seg R ω c 11 x31 := chain s30 move31
        refine ⟨11,by decide,x31,s31,?_,?_,?_,?_,?_⟩
        · simp [x31,x30,x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] ; rfl
        · simp [x31,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign] ; rfl
        · rfl
        · rfl
        · rw [countEq]
          simp [hTag,hOver,hK,x31]
      ·
        let x32 : Config w := {x30 with pc:=(e+11)}
        have m32_7 : x30.mem 7=v k-v m := by simp [x30,Config.assign]
        have f32 : R[x30.pc]?=some (.bltz 7 res) := pc30.symm ▸ I10
        have move32 : Seg R ω x30 1 x32 := by
          apply atTick f32 (by trivial)
          simp only [step,f32,m32_7,signK] ; simp [hK,x32,pc30,Nat.add_assoc]
        have pc32 : x32.pc=(e+11) := rfl
        have s32 : Seg R ω c 11 x32 := chain s30 move32
        let x33 : Config w := {x32.assign 1 (v (t+1)) with pc:=(e+12)}
        have m33_5 : x32.mem 5=v t := by simpa [x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] using textMem
        have m33_2 : x32.mem 2=v 1 := by simp [x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign]
        have f33 : R[x32.pc]?=some (.add 1 5 2) := pc32.symm ▸ I11
        have move33 : Seg R ω x32 1 x33 := by
          apply atTick f33 (by change ¬protectedReg 1; decide)
          have regEq : x32.mem 5 + x32.mem 2 = v (t+1) := by
            rw [m33_5,m33_2]
            exact BitVec.ofNat_add_ofNat _ _
          simp only [step,f33] ; simp [regEq,x33,Config.assign,pc32,Nat.add_assoc]
        have pc33 : x33.pc=(e+12) := rfl
        have s33 : Seg R ω c 12 x33 := chain s32 move33
        let x34 : Config w := {x33 with pc:=(e+21)}
        have f34 : R[x33.pc]?=some (.jmp (e+21)) := pc33.symm ▸ I12
        have move34 : Seg R ω x33 1 x34 := by
          apply atTick f34 (by trivial)
          simp only [step,f34] ; simp [x34]
        have pc34 : x34.pc=(e+21) := rfl
        have s34 : Seg R ω c 13 x34 := chain s33 move34
        let x35 : Config w := {x34.assign 7 (v (tag &&& 1)) with pc:=(e+22)}
        have m35_4 : x34.mem 4=v tag := by simpa [x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] using tagMem
        have m35_2 : x34.mem 2=v 1 := by simp [x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign]
        have f35 : R[x34.pc]?=some (.band 7 4 2) := pc34.symm ▸ I21
        have move35 : Seg R ω x34 1 x35 := by
          apply atTick f35 (by change ¬protectedReg 7; decide)
          have regEq : x34.mem 4 &&& x34.mem 2 = v (tag &&& 1) := by
            rw [m35_4,m35_2]
            exact BitVec.ofNat_and.symm
          simp only [step,f35] ; simp [regEq,x35,Config.assign,pc34,Nat.add_assoc]
        have pc35 : x35.pc=(e+22) := rfl
        have s35 : Seg R ω c 14 x35 := chain s34 move35
        let x36 : Config w := {x35.assign 7 (v (tag &&& 1)-v 1) with pc:=(e+23)}
        have m36_7 : x35.mem 7=v (tag &&& 1) := by simp [x35,Config.assign]
        have m36_2 : x35.mem 2=v 1 := by simp [x35,x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign]
        have f36 : R[x35.pc]?=some (.sub 7 7 2) := pc35.symm ▸ I22
        have move36 : Seg R ω x35 1 x36 := by
          apply atTick f36 (by change ¬protectedReg 7; decide)
          have regEq : x35.mem 7 - x35.mem 2 = v (tag &&& 1)-v 1 := by
            rw [m36_7,m36_2]
          simp only [step,f36] ; simp [regEq,x36,Config.assign,pc35,Nat.add_assoc]
        have pc36 : x36.pc=(e+23) := rfl
        have s36 : Seg R ω c 15 x36 := chain s35 move36
        by_cases hOne : (tag &&& 1)<1
        ·
          let x37 : Config w := {x36 with pc:=(e+25)}
          have m37_7 : x36.mem 7=v (tag &&& 1)-v 1 := by simp [x36,Config.assign]
          have f37 : R[x36.pc]?=some (.bltz 7 (e+25)) := pc36.symm ▸ I23
          have move37 : Seg R ω x36 1 x37 := by
            apply atTick f37 (by trivial)
            simp only [step,f37,m37_7,signOne] ; simp [x37,pc36,Nat.add_assoc]
            all_goals have hbit := hOne; simp at hbit; omega
          have pc37 : x37.pc=(e+25) := rfl
          have s37 : Seg R ω c 16 x37 := chain s36 move37
          let x38 : Config w := {x37.assign 1 (v 1) with pc:=(e+26)}
          have f38 : R[x37.pc]?=some (.one 1) := pc37.symm ▸ I25
          have move38 : Seg R ω x37 1 x38 := by
            apply atTick f38 (by change ¬protectedReg 1; decide)
            have regEq : (1 : BitVec w) = v 1 := by
              rfl
            simp only [step,f38] ; simp [regEq,x38,Config.assign,pc37,Nat.add_assoc]
          have pc38 : x38.pc=(e+26) := rfl
          have s38 : Seg R ω c 17 x38 := chain s37 move38
          refine ⟨17,by decide,x38,s38,?_,?_,?_,?_,?_⟩
          · simp [x38,x37,x36,x35,x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] ; rfl
          · simp [x38,x37,x36,x35,x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign] ; rfl
          · rfl
          · rfl
          · rw [countEq]
            simp only [hTag,hOver,hK,hOne,and_false,false_and,or_false,not_false_eq_true,if_true,if_false] 
            exact ⟨rfl,by simp [x38,Config.assign] ; rfl⟩
        ·
          let x39 : Config w := {x36 with pc:=(e+24)}
          have m39_7 : x36.mem 7=v (tag &&& 1)-v 1 := by simp [x36,Config.assign]
          have f39 : R[x36.pc]?=some (.bltz 7 (e+25)) := pc36.symm ▸ I23
          have move39 : Seg R ω x36 1 x39 := by
            apply atTick f39 (by trivial)
            simp only [step,f39,m39_7,signOne] ; simp [x39,pc36,Nat.add_assoc]
            all_goals have hbit := hOne; simp at hbit; omega
          have pc39 : x39.pc=(e+24) := rfl
          have s39 : Seg R ω c 16 x39 := chain s36 move39
          let x40 : Config w := {x39 with pc:=(e+26)}
          have f40 : R[x39.pc]?=some (.jmp (e+26)) := pc39.symm ▸ I24
          have move40 : Seg R ω x39 1 x40 := by
            apply atTick f40 (by trivial)
            simp only [step,f40] ; simp [x40]
          have pc40 : x40.pc=(e+26) := rfl
          have s40 : Seg R ω c 17 x40 := chain s39 move40
          refine ⟨17,by decide,x40,s40,?_,?_,?_,?_,?_⟩
          · simp [x40,x39,x36,x35,x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,x1,Config.assign] ; rfl
          · simp [x40,x39,x36,x35,x34,x33,x32,x30,x29,x25,x24,x23,x5,x4,x3,x2,Config.assign] ; rfl
          · rfl
          · rfl
          · rw [countEq]
            simp only [hTag,hOver,hK,hOne,and_false,false_and,or_false,not_false_eq_true,if_false] 
            exact ⟨rfl,by simp [x40,x39,x36,x35,x34,x33,Config.assign] ; rfl⟩
private theorem hammingMem {k a : ℕ} {P T : List ℕ} :
    a ∈ occurrenceStarts k P T .allH ↔ a ∈ OccH k P T := by
  classical
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro h
    apply Finset.mem_filter.mpr
    have := h.1
    exact ⟨Finset.mem_range.mpr (by omega),h⟩

private theorem editMem {k a : ℕ} {P T : List ℕ} :
    a ∈ occurrenceStarts k P T .allE ↔ a ∈ PMEdits.Main.Occ k P T := by
  classical
  constructor
  · intro hm
    exact (Finset.mem_filter.mp hm).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩

private theorem reportMem {q : ℕ} {f : Finset ℕ} {S : Set ℕ}
    (hval : f=Finset.range q) (hm : ∀ a, a∈f ↔ a∈S) :
    (List.range q).reverse.Nodup ∧ ∀ a, a∈(List.range q).reverse ↔ a∈S := by
  refine ⟨List.nodup_reverse.mpr List.nodup_range,?_⟩
  intro a
  rw [←hm,hval]
  simp

private theorem directAnswer (k : ℕ) (P T : List ℕ) (κ : QKind) (q : ℕ)
    (mode : directCount k T.length P.length κ=some q) : AnswerOK k P T (List.range q).reverse κ := by
  obtain ⟨hLong,hShort,eLong,eShort,_⟩ := boundary_query_positions k P T
  have noneH (h : T.length < P.length) : OccH k P T=∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    have hx' := hammingMem.mpr hx
    simp [hLong h] at hx'
  have noneE (h : T.length+k < P.length) : PMEdits.Main.Occ k P T=∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    have hx' := editMem.mpr hx
    simp [eLong h] at hx'
  cases κ with
  | oneH =>
    by_cases large : T.length < P.length
    · simp [directCount,large] at mode
      subst q
      exact Or.inl ⟨rfl,noneH large⟩
    · by_cases small : P.length≤k
      · simp [directCount,large,small] at mode
        subst q
        refine Or.inr ⟨0,hammingMem.mp ?_,rfl⟩
        rw [hShort (by omega) small]
        simp
      · simp [directCount,large,small] at mode
  | allH =>
    by_cases large : T.length < P.length
    · simp [directCount,large] at mode
      subst q
      exact reportMem (by simpa using hLong large) (fun _ => hammingMem)
    · by_cases small : P.length≤k
      · simp [directCount,large,small] at mode
        subst q
        exact reportMem (hShort (by omega) small) (fun _ => hammingMem)
      · simp [directCount,large,small] at mode
  | oneE =>
    by_cases large : T.length+k < P.length
    · simp [directCount,large] at mode
      subst q
      exact Or.inl ⟨rfl,noneE large⟩
    · by_cases small : P.length≤k
      · simp [directCount,large,small] at mode
        subst q
        refine Or.inr ⟨0,editMem.mp ?_,rfl⟩
        rw [eShort small]
        simp
      · simp [directCount,large,small] at mode
  | allE =>
    by_cases large : T.length+k < P.length
    · simp [directCount,large] at mode
      subst q
      exact reportMem (by simpa using eLong large) (fun _ => editMem)
    · by_cases small : P.length≤k
      · simp [directCount,large,small] at mode
        subst q
        exact reportMem (eShort small) (fun _ => editMem)
      · simp [directCount,large,small] at mode

private theorem countFits {k t m w q : ℕ} {κ : QKind} (h : t+k+1<2^(w-1))
    (hf : directCount k t m κ=some q) : q<2^(w-1) := by
  cases κ <;> simp only [directCount] at hf <;> split at hf
  all_goals first | injection hf with he; omega | split at hf <;> simp_all ; omega

theorem solution : DirectQueryFrontSpec := by
  intro R e res block w ω c k T P tail κ small hm ht hpc tag text threshold input
  have hlen : (directHeader e res).length = 26 := rfl
  have header (i : ℕ) (hi : i<26) : R[e+i]?=(directHeader e res)[i]? := by
    have t := block i (by omega)
    rw [directQueryFront,List.getElem?_append_left (by omega)] at t
    exact t
  have stream (i : ℕ) (hi : i<8) : R[e+26+i]?=(directStream (e+26))[i]? := by
    have t := block (26+i) (by omega)
    rw [directQueryFront,List.getElem?_append_right (by omega),hlen] at t
    simpa [Nat.add_assoc] using t
  obtain ⟨n,hn,d,tr,len,one,keep,out,route⟩ := headerPath e res header ω c k T.length P.length
    (P++tail) κ small hm ht hpc tag text threshold input
  dsimp only
  cases hq : directCount k T.length P.length κ with
  | none =>
    rw [hq] at route
    refine ⟨n,by simp; omega,?_,tr.ready,?_⟩
    · rw [tr.last]
      exact ⟨route,len,keep,out⟩
    · intro z hz
      have h := tr.frame z hz
      exact ⟨h.1,h.2,spaceFrame h⟩
  | some q =>
    rw [hq] at route
    obtain ⟨atLoop,qn⟩ := route
    have hw : 0<w := by
      cases w with
      | zero => norm_num at small
      | succ _ => exact Nat.zero_lt_succ _
    obtain ⟨pc,letters,outputs,ready,frame⟩ := direct_query_stream R (e+26) stream w ω d P tail q
      hw hm (countFits ht hq) atLoop len qn one keep
    let B := 4*(P.length+q)+4
    let last := run R ω d B
    have seg : Seg R ω d B last := by
      refine ⟨rfl,ready,?_⟩
      intro z hz
      obtain ⟨coin,mem,_⟩ := frame z hz
      exact ⟨coin,fun r hreg => mem r (by rcases hreg with h|h|h|h <;> omega)
        (by rcases hreg with h|h|h|h <;> omega) (by rcases hreg with h|h|h|h <;> omega)⟩
    have all := chain tr seg
    refine ⟨n+B,by dsimp [B]; omega,?_,all.ready,?_⟩
    · rw [all.last]
      exact ⟨by simpa [last,B,Nat.add_assoc] using pc,letters,
        outputs.trans (by rw [out]),directAnswer k P T κ q hq⟩
    · intro z hz
      have h := all.frame z hz
      exact ⟨h.1,h.2,spaceFrame h⟩
