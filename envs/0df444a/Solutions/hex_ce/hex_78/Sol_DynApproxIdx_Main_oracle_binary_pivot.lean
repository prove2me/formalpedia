-- Prove2me | solution 1 for DynApproxIdx.Main.oracle_binary_pivot
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:55:06.349904+00:00
-- url     : https://prove2.me/submissions/545dc04e-54df-42c4-a000-5d075365edcb

import Mathlib
import Definitions.hex_b8.hex_fd.Def_DynApproxIdx_Main_OraclePivot
open DynApproxIdx.Main DynBrooks
set_option linter.unusedSimpArgs false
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

private def StateAt {w : ℕ} (st : Config w) (base l lo hi v : ℕ) : Prop :=
  st.pc=base ∧ st.input=[] ∧ st.mem 0=0 ∧ st.mem 1=1 ∧ st.mem 2=BitVec.ofNat w l ∧
  st.mem 3=BitVec.ofNat w lo ∧ st.mem 4=BitVec.ofNat w hi ∧ st.mem 5=BitVec.ofNat w v

private theorem terminal {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : Config w) (cnt l q v : ℕ) (hs : StateAt st base l q q v) :
    let res := (oStep P ω m f)^[3] (st,cnt)
    res.1.pc=done ∧ res.1.input=[] ∧ res.1.output=st.output ∧ res.2=cnt ∧
    res.1.coinPos=st.coinPos ∧ ∀ r, r≠7 → res.1.mem r=st.mem r := by
  obtain ⟨pc,inp,h0,h1,h2,h3,h4,h5⟩ := hs
  have b0 : P[base]?=some (.sub 7 3 4) := block 0 (by decide)
  have b1 : P[base+1]?=some (.bltz 7 (base+3)) := block 1 (by decide)
  have b2 : P[base+2]?=some (.jmp done) := block 2 (by decide)
  simp [Function.iterate_succ_apply,oStep,IsCompleted,step,pc,b0,b1,b2,Config.assign,h3,h4,inp,Function.update_apply]; tauto
private theorem iterate_range {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : Config w) (cnt l lo hi v : ℕ) (hs : StateAt st base l lo hi v)
    (hl : l < lo) (hlo : lo < hi) (hm : hi ≤ m)
    (cap : 2*m+v+f l ((lo+hi)/2)+3 < 2^(w-1)) :
    let mid := (lo+hi)/2
    let small := f l mid < v
    let res := (oStep P ω m f)^[12] (st,cnt)
    StateAt res.1 base l (if small then mid+1 else lo) (if small then hi else mid) v ∧
      res.1.output=st.output++[1,l,mid] ∧ res.2=cnt+1 ∧ res.1.coinPos=st.coinPos ∧
      ∀ r, 9 ≤ r → res.1.mem r=st.mem r := by
  obtain ⟨pc,inp,h0,h1,h2,h3,h4,h5⟩ := hs
  have b0 : P[base]?=some (.sub 7 3 4) := block 0 (by decide)
  have b1 : P[base+1]?=some (.bltz 7 (base+3)) := block 1 (by decide)
  have b2 : P[base+2]?=some (.jmp done) := block 2 (by decide)
  have b3 : P[base+3]?=some (.add 6 3 4) := block 3 (by decide)
  have b4 : P[base+4]?=some (.shr 6 6 1) := block 4 (by decide)
  have b5 : P[base+5]?=some (.write 1) := block 5 (by decide)
  have b6 : P[base+6]?=some (.write 2) := block 6 (by decide)
  have b7 : P[base+7]?=some (.write 6) := block 7 (by decide)
  have b8 : P[base+8]?=some (.read 8) := block 8 (by decide)
  have b9 : P[base+9]?=some (.sub 7 8 5) := block 9 (by decide)
  have b10 : P[base+10]?=some (.bltz 7 (base+13)) := block 10 (by decide)
  have b11 : P[base+11]?=some (.add 4 6 0) := block 11 (by decide)
  have b12 : P[base+12]?=some (.jmp base) := block 12 (by decide)
  have b13 : P[base+13]?=some (.add 3 6 1) := block 13 (by decide)
  have b14 : P[base+14]?=some (.jmp base) := block 14 (by decide)
  let mid := (lo+hi)/2
  have lg : l < mid := by dsimp [mid];omega
  have mg : mid ≤ m := by dsimp [mid];omega
  have wc : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have wp : 1 < 2^w := by omega
  have wpos : w ≠ 0 := by intro hz;subst w;norm_num at wp
  have si : (BitVec.ofNat w lo-BitVec.ofNat w hi).msb=true := by rw [natSign lo hi (by omega) (by omega)];simp [hlo]
  have loword : (BitVec.ofNat w l).toNat=l := Nat.mod_eq_of_lt (by omega)
  have oneval : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt wp
  have sw : (BitVec.ofNat w lo+BitVec.ofNat w hi) >>> (1:BitVec w).toNat=BitVec.ofNat w mid := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_add,BitVec.toNat_ofNat,oneval]
    rw [Nat.mod_eq_of_lt (show lo < 2^w by omega),Nat.mod_eq_of_lt (show hi < 2^w by omega),
      Nat.mod_eq_of_lt (show lo+hi < 2^w by omega),Nat.mod_eq_of_lt (show mid < 2^w by omega),Nat.shiftRight_eq_div_pow]
  have midword : (BitVec.ofNat w mid).toNat=mid := Nat.mod_eq_of_lt (by omega)
  have query : oracleReply m f (st.output++[1,l,mid])=f l mid := by simp [oracleReply,lg,mg]
  have sign := natSign (w:=w) (f l mid) v (by dsimp [mid];omega) (by omega)
  have plus : BitVec.ofNat w mid + 1=BitVec.ofNat w (mid+1) := (BitVec.ofNat_add mid 1).symm
  let c1 := st.assign 7 (st.mem 3-st.mem 4)
  let c3 := { c1 with pc := base+3 }
  let c4 := c3.assign 6 (BitVec.ofNat w lo+BitVec.ofNat w hi)
  let c5 := c4.assign 6 (BitVec.ofNat w mid)
  let c6 := { c5 with pc := base+6, output := st.output++[1] }
  let c7 := { c6 with pc := base+7, output := st.output++[1,l] }
  let c8 := { c7 with pc := base+8, output := st.output++[1,l,mid] }
  let c9 := { (feed c8 [f l mid]).assign 8 (BitVec.ofNat w (f l mid)) with input:=[] }
  let c10 := c9.assign 7 (BitVec.ofNat w (f l mid)-BitVec.ofNat w v)
  have t0 : oStep P ω m f (st,cnt)=(c1,cnt) := by simp [oStep,IsCompleted,step,c1,pc,b0,inp]
  have pc1 : c1.pc=base+1 := by simp [c1,Config.assign,feed,pc,Nat.add_assoc]
  have f1 : P[c1.pc]?=some (.bltz 7 (base+3)) := by rw [pc1]; exact b1
  have t1 : oStep P ω m f (c1,cnt)=(c3,cnt) := by
    simp only [oStep,IsCompleted,f1,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
  have pc2 : c3.pc=base+3 := by simp [c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f2 : P[c3.pc]?=some (.add 6 3 4) := by rw [pc2]; exact b3
  have t2 : oStep P ω m f (c3,cnt)=(c4,cnt) := by
    simp only [oStep,IsCompleted,f2,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
  have pc3 : c4.pc=base+4 := by simp [c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f3 : P[c4.pc]?=some (.shr 6 6 1) := by rw [pc3]; exact b4
  have t3 : oStep P ω m f (c4,cnt)=(c5,cnt) := by
    simp only [oStep,IsCompleted,f3,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
    simpa only [Nat.mod_eq_of_lt wp,oneval] using congrArg (Function.update (Function.update st.mem 7 (BitVec.ofNat w lo-BitVec.ofNat w hi)) 6) sw
  have pc4 : c5.pc=base+5 := by simp [c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f4 : P[c5.pc]?=some (.write 1) := by rw [pc4]; exact b5
  have t4 : oStep P ω m f (c5,cnt)=(c6,cnt) := by
    simp only [oStep,IsCompleted,f4,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]; omega
  have pc5 : c6.pc=base+6 := by simp [c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f5 : P[c6.pc]?=some (.write 2) := by rw [pc5]; exact b6
  have t5 : oStep P ω m f (c6,cnt)=(c7,cnt) := by
    simp only [oStep,IsCompleted,f5,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
  have pc6 : c7.pc=base+7 := by simp [c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f6 : P[c7.pc]?=some (.write 6) := by rw [pc6]; exact b7
  have t6 : oStep P ω m f (c7,cnt)=(c8,cnt) := by
    simp only [oStep,IsCompleted,f6,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
  have pc7 : c8.pc=base+8 := by simp [c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f7 : P[c8.pc]?=some (.read 8) := by rw [pc7]; exact b8
  have t7 : oStep P ω m f (c8,cnt)=(c9,cnt+1) := by
    simp only [oStep,IsCompleted,f7,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc,b8,step,Instr.read.injEq]
  have pc8 : c9.pc=base+9 := by simp [c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
  have f8 : P[c9.pc]?=some (.sub 7 8 5) := by rw [pc8]; exact b9
  have t8 : oStep P ω m f (c9,cnt+1)=(c10,cnt+1) := by
    simp only [oStep,IsCompleted,f8,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
    simp [c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
  by_cases sm : f l mid < v
  · have sign' : (BitVec.ofNat w (f l mid)-BitVec.ofNat w v).msb=true := by simp [sign,sm]
    let cf := { c10 with pc := base+13 }
    let cg := cf.assign 3 (BitVec.ofNat w (mid+1))
    let ch := { cg with pc:=base }
    have pc9 : c10.pc=base+10 := by simp [c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f9 : P[c10.pc]?=some (.bltz 7 (base+13)) := by rw [pc9]; exact b10
    have t9 : oStep P ω m f (c10,cnt+1)=(cf,cnt+1) := by
      simp only [oStep,IsCompleted,f9,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc,sign']
    have pc10 : cf.pc=base+13 := by simp [cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f10 : P[cf.pc]?=some (.add 3 6 1) := by rw [pc10]; exact b13
    have t10 : oStep P ω m f (cf,cnt+1)=(cg,cnt+1) := by
      simp only [oStep,IsCompleted,f10,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
      congr 1
    have pc11 : cg.pc=base+14 := by simp [cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f11 : P[cg.pc]?=some (.jmp base) := by rw [pc11]; exact b14
    have t11 : oStep P ω m f (cg,cnt+1)=(ch,cnt+1) := by
      simp only [oStep,IsCompleted,f11,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
    have reach : (oStep P ω m f)^[12] (st,cnt)=(ch,cnt+1) := by
      simp only [Function.iterate_succ_apply,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,Function.iterate_zero, id_eq]
    rw [reach]
    change StateAt ch base l (if f l mid < v then mid+1 else lo) (if f l mid < v then hi else mid) v ∧ ch.output=st.output++[1,l,mid] ∧ cnt+1=cnt+1 ∧ ch.coinPos=st.coinPos ∧ ∀ r, 9 ≤ r → ch.mem r=st.mem r
    simp only [sm,if_true,if_false]
    refine ⟨?_,by trivial,by trivial,by trivial,?_⟩
    · simp [StateAt,ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,h0,h1,h2,h3,h4,h5]
    · intro r hr
      have h3' : r ≠ 3 := by omega
      have h4' : r ≠ 4 := by omega
      have h6' : r ≠ 6 := by omega
      have h7' : r ≠ 7 := by omega
      have h8' : r ≠ 8 := by omega
      simp [ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,Function.update_of_ne,h3',h4',h6',h7',h8']
  · have sign' : (BitVec.ofNat w (f l mid)-BitVec.ofNat w v).msb=false := by simp [sign,sm]
    let cf := { c10 with pc := base+11 }
    let cg := cf.assign 4 (BitVec.ofNat w mid)
    let ch := { cg with pc:=base }
    have pc9 : c10.pc=base+10 := by simp [c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f9 : P[c10.pc]?=some (.bltz 7 (base+13)) := by rw [pc9]; exact b10
    have t9 : oStep P ω m f (c10,cnt+1)=(cf,cnt+1) := by
      simp only [oStep,IsCompleted,f9,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc,sign']
    have pc10 : cf.pc=base+11 := by simp [cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f10 : P[cf.pc]?=some (.add 4 6 0) := by rw [pc10]; exact b11
    have t10 : oStep P ω m f (cf,cnt+1)=(cg,cnt+1) := by
      simp only [oStep,IsCompleted,f10,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
    have pc11 : cg.pc=base+12 := by simp [cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,pc,Nat.add_assoc]
    have f11 : P[cg.pc]?=some (.jmp base) := by rw [pc11]; exact b12
    have t11 : oStep P ω m f (cg,cnt+1)=(ch,cnt+1) := by
      simp only [oStep,IsCompleted,f11,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step]
      simp [ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,feed,Config.assign,pc,inp,h0,h1,h2,h3,h4,h5,si,sw,oneval,loword,midword,query,plus,Nat.add_assoc,List.append_assoc]
    have reach : (oStep P ω m f)^[12] (st,cnt)=(ch,cnt+1) := by
      simp only [Function.iterate_succ_apply,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,Function.iterate_zero, id_eq]
    rw [reach]
    change StateAt ch base l (if f l mid < v then mid+1 else lo) (if f l mid < v then hi else mid) v ∧ ch.output=st.output++[1,l,mid] ∧ cnt+1=cnt+1 ∧ ch.coinPos=st.coinPos ∧ ∀ r, 9 ≤ r → ch.mem r=st.mem r
    simp only [sm,if_true,if_false]
    refine ⟨?_,by trivial,by trivial,by trivial,?_⟩
    · simp [StateAt,ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,h0,h1,h2,h3,h4,h5]
    · intro r hr
      have h3' : r ≠ 3 := by omega
      have h4' : r ≠ 4 := by omega
      have h6' : r ≠ 6 := by omega
      have h7' : r ≠ 7 := by omega
      have h8' : r ≠ 8 := by omega
      simp [ch,cg,cf,c10,c9,c8,c7,c6,c5,c4,c3,c1,Config.assign,feed,Function.update_of_ne,h3',h4',h6',h7',h8']

private def PivotFinish {w : ℕ} (st : Config w) (cnt done l v m : ℕ) (f : ℕ → ℕ → ℕ)
    (lo hi n : ℕ) (P : Program) (ω : ℕ → BitVec w) : Prop :=
  ∃ (j : ℕ) (qs : List ℕ), lo ≤ j ∧ j ≤ hi ∧ v ≤ f l j ∧
    (∀ x, lo ≤ x → x < j → f l x < v) ∧ qs.length ≤ n ∧
    (∀ x ∈ qs, lo ≤ x ∧ x < hi) ∧
    let res := (oStep P ω m f)^[12*qs.length+3] (st,cnt)
    res.1.pc=done ∧ res.1.input=[] ∧ res.2=cnt+qs.length ∧
    res.1.output=st.output++qs.flatMap (fun x => [1,l,x]) ∧ res.1.coinPos=st.coinPos ∧
    res.1.mem 0=st.mem 0 ∧ res.1.mem 1=st.mem 1 ∧ res.1.mem 2=st.mem 2 ∧
    res.1.mem 3=BitVec.ofNat w j ∧ res.1.mem 4=BitVec.ofNat w j ∧ res.1.mem 5=st.mem 5 ∧
    ∀ r, 9 ≤ r → res.1.mem r=st.mem r

private theorem closePivot {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : Config w) (cnt l q v n : ℕ) (hs : StateAt st base l q q v) (hit : v ≤ f l q) :
    PivotFinish st cnt done l v m f q q n P ω := by
  obtain ⟨pc,inp,out,cnt',coin,frame⟩ := terminal P ω m f base done block st cnt l q v hs
  refine ⟨q,[],le_rfl,le_rfl,hit,by intros;omega,by simp,by simp,?_⟩
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,List.flatMap_nil,List.append_nil]
  obtain ⟨_,_,_,_,_,h3,h4,_⟩ := hs
  exact ⟨pc,inp,cnt',out,coin,frame 0 (by decide),frame 1 (by decide),frame 2 (by decide),
    (frame 3 (by decide)).trans h3,(frame 4 (by decide)).trans h4,frame 5 (by decide),
    fun r hr => frame r (by omega)⟩

private theorem runPivot {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : Config w) (cnt l lo hi v n : ℕ) (hs : StateAt st base l lo hi v)
    (hl : l < lo) (hb : lo ≤ hi) (hm : hi ≤ m) (hit : v ≤ f l hi)
    (hmon : MonotoneOnIntervals m f)
    (cap : ∀ j, l < j → j ≤ m → 2*m+v+f l j+3 < 2^(w-1)) (hlen : hi+1-lo ≤ 2^n) :
    PivotFinish st cnt done l v m f lo hi n P ω := by
  induction n generalizing st cnt lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    obtain rfl : lo=hi := by omega
    exact closePivot P ω m f base done block st cnt l lo v 0 hs hit
  | succ n ih =>
    by_cases eq : lo=hi
    · subst hi
      exact closePivot P ω m f base done block st cnt l lo v (n+1) hs hit
    let mid := (lo+hi)/2
    have midlo : lo ≤ mid := by dsimp [mid];omega
    have midhi : mid < hi := by dsimp [mid];omega
    let a := (oStep P ω m f)^[12] (st,cnt)
    have one := iterate_range P ω m f base done block st cnt l lo hi v hs hl (by omega) hm (cap mid (by omega) (by omega))
    let small := f l mid < v
    let left := if small then mid+1 else lo
    let right := if small then hi else mid
    change StateAt a.1 base l left right v ∧ a.1.output=st.output++[1,l,mid] ∧ a.2=cnt+1 ∧
      a.1.coinPos=st.coinPos ∧ ∀ r, 9 ≤ r → a.1.mem r=st.mem r at one
    obtain ⟨sa,oa,ca,ia,fa⟩ := one
    have halflen : hi+1-lo ≤ 2^n*2 := by simpa only [pow_succ] using hlen
    have subrange : lo ≤ left ∧ left ≤ right ∧ right ≤ hi ∧ v ≤ f l right ∧ right+1-left ≤ 2^n := by
      by_cases h : f l mid < v <;> simp [left,right,small,h] <;> dsimp [mid] at * <;> omega
    obtain ⟨j,qs,jlo,jhi,good,first,number,queried,finish⟩ :=
      ih a.1 a.2 left right sa (by omega) subrange.2.1 (by omega) subrange.2.2.2.1 subrange.2.2.2.2
    refine ⟨j,mid::qs,by omega,by omega,good,?_,by simpa using Nat.succ_le_succ number,?_,?_⟩
    · intro x hx hxj
      by_cases L : left ≤ x
      · exact first x L hxj
      by_cases h : f l mid < v
      · have : x ≤ mid := by simp [left,small,h] at L;omega
        exact lt_of_le_of_lt (hmon l x l mid le_rfl (by omega) this (by omega)) h
      · simp [left,small,h] at L
        omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact ⟨midlo,midhi⟩
      · have := queried x hh
        omega
    · have steps : 12*(mid::qs).length+3=(12*qs.length+3)+12 := by simp; omega
      simp only [steps]
      rw [Function.iterate_add_apply]
      change _ at finish
      obtain ⟨pc,inp,num,out,coin,h0,h1,h2,h3,h4,h5,frame⟩ := finish
      obtain ⟨_,_,s0,s1,s2,_,_,s5⟩ := hs
      obtain ⟨_,_,a0,a1,a2,_,_,a5⟩ := sa
      refine ⟨pc,inp,?_,?_,coin.trans ia,h0.trans (a0.trans s0.symm),
        h1.trans (a1.trans s1.symm),h2.trans (a2.trans s2.symm),h3,h4,h5.trans (a5.trans s5.symm),
        fun r hr => (frame r hr).trans (fa r hr)⟩
      · rw [num,ca,List.length_cons];omega
      · rw [out,oa]
        simp [List.flatMap_cons,List.append_assoc]
theorem solution {w : ℕ} (P : DynBrooks.Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base done : ℕ) (block : ∀ i < 15, P[base+i]?=(pivotCode base done)[i]?)
    (st : DynBrooks.Config w) (cnt l lo hi v : ℕ)
    (pc : st.pc=base) (inp : st.input=[]) (zero : st.mem 0=0) (one : st.mem 1=1)
    (start : st.mem 2=BitVec.ofNat w l) (lower : st.mem 3=BitVec.ofNat w lo)
    (upper : st.mem 4=BitVec.ofNat w hi) (weight : st.mem 5=BitVec.ofNat w v)
    (hl : l < lo) (hb : lo ≤ hi) (hm : hi ≤ m) (hit : v ≤ f l hi)
    (mono : MonotoneOnIntervals m f)
    (cap : ∀ j, l < j → j ≤ m → 2*m+v+f l j+3 < 2^(w-1)) :
    ∃ (j : ℕ) (qs : List ℕ), lo ≤ j ∧ j ≤ hi ∧ v ≤ f l j ∧
      (∀ x, lo ≤ x → x < j → f l x < v) ∧ qs.length ≤ Nat.clog 2 (hi+1-lo) ∧
      (∀ x ∈ qs, lo ≤ x ∧ x < hi) ∧
      let res := (oStep P ω m f)^[12*qs.length+3] (st,cnt)
      res.1.pc=done ∧ res.1.input=[] ∧ res.2=cnt+qs.length ∧
      res.1.output=st.output++qs.flatMap (fun x => [1,l,x]) ∧ res.1.coinPos=st.coinPos ∧
      res.1.mem 0=st.mem 0 ∧ res.1.mem 1=st.mem 1 ∧ res.1.mem 2=st.mem 2 ∧
      res.1.mem 3=BitVec.ofNat w j ∧ res.1.mem 4=BitVec.ofNat w j ∧ res.1.mem 5=st.mem 5 ∧
      ∀ r, 9 ≤ r → res.1.mem r=st.mem r := by
  exact runPivot P ω m f base done block st cnt l lo hi v _ ⟨pc,inp,zero,one,start,lower,upper,weight⟩
    hl hb hm hit mono cap (Nat.le_pow_clog (by decide) _)
